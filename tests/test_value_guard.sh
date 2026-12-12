#!/usr/bin/env bash
# Exercise the real guard with the pinned Lean on PATH. No Mathlib or network required.
set -euo pipefail
guard="$(cd "$(dirname "$0")/.." && pwd)/tools/oma_guard.lean"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
cat > Catalogue.lean <<'LEAN'
universe u
opaque placeholder : Type u → Prop := fun _ => True
theorem target.{v} (α : Type v) : placeholder α → placeholder α := id
theorem fixed.{v} (_ : Type v) : placeholder Nat → placeholder Nat := id
theorem mixed.{v} (α : Type v) : placeholder Nat → placeholder α → placeholder α := fun _ => id
opaque plain : Nat := 1
theorem basic : plain = plain := rfl
LEAN
lean -o Catalogue.olean Catalogue.lean
{
  echo 'import Catalogue'
  cat "$guard"
  cat <<'LEAN'
universe w
def OMA.answer.{z} : Type z → Prop := fun _ => True
theorem good : placeholder.{w} = OMA.answer.{w} → type_of% @target.{w} := fun _ _ => id
/-- info: OMA guard: ok -/
#guard_msgs in
#oma_guard value good @target placeholder

theorem specialized : placeholder.{0} = OMA.answer.{0} → type_of% @target.{w} := fun _ _ => id
/-- error: OMA guard: specialized does not have the catalogued statement's type -/
#guard_msgs in
#oma_guard value specialized @target placeholder

theorem wrongTarget : placeholder.{w} = OMA.answer.{w} → type_of% @fixed.{w} := fun _ _ => id
/-- error: OMA guard: expected one universe shared by the placeholder and statement -/
#guard_msgs in
#oma_guard value wrongTarget @fixed placeholder

theorem both : placeholder.{w} = OMA.answer.{w} → type_of% @mixed.{w} := fun _ _ _ => id
/-- error: OMA guard: expected one universe shared by the placeholder and statement -/
#guard_msgs in
#oma_guard value both @mixed placeholder

theorem mono : plain = plain → type_of% @basic := fun _ => rfl
/-- error: OMA guard: OMA.answer must have the placeholder's universe arity -/
#guard_msgs in
#oma_guard value mono @basic plain
LEAN
} > Guard.lean
lean Guard.lean

{
  echo 'import Catalogue'
  cat "$guard"
  cat <<'LEAN'
def OMA.answer : Nat := 7
theorem good : plain = OMA.answer → type_of% @basic := fun _ => rfl
/-- info: OMA guard: ok -/
#guard_msgs in
#oma_guard value good @basic plain
LEAN
} > Plain.lean
lean Plain.lean
