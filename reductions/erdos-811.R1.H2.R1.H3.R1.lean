import OMAReductions.R_erdos_811_R1_H2_R1
import Mathlib

open Finset Filter MeasureTheory

namespace OMA.R_erdos_811_R1_H2_R1_H3_R1

def H1 : Prop := by
  classical
  exact
  let P := fun k : ℕ => (Fin k → Fin 6) → Set.Icc (0:ℝ) 1
  let M := fun k (p:P k) (b:(Fin k→Fin 6)→Bool) => ∑ q ∈ univ.filter (fun q => b q), (p q:ℝ)
  let π := fun k (p:P (k+1)) (q:Fin k→Fin 6) => (⟨min 1 (∑ i, (p (Fin.snoc q i):ℝ)),
    le_min zero_le_one (sum_nonneg fun i _ => (p (Fin.snoc q i)).2.1), min_le_left _ _⟩ : Set.Icc (0:ℝ) 1)
  let s := fun k (p:P k) (a b:Fin k) => univ.filter fun (i,j) => i<j ∧
    (0<M k p (fun q => decide (q a=i ∧ q b=j)) ∨ 0<M k p (fun q => decide (q a=j ∧ q b=i)))
  let C := fun e : Fin 6 × Fin 6 => ({e.1,e.2} : Finset (Fin 6))
  let D := fun (μ:∀ k, ProbabilityMeasure (P k)) k => (μ k:Measure (P k))
  let cap := fun μ (C:Finset (BitVec 15)) =>
    ∀ᵐ p ∂(D μ 2), ∃ z∈C, ∃ σ:Equiv.Perm (Fin 6), ∀ i j, i<j →
      !z.getLsbD ((![0,5,9,12,14,15] : Fin 6→ℕ) i+(j.val-(i.val+1))) →
        (p ![σ i,σ j]:ℝ)+(p ![σ j,σ i]:ℝ)=0
  ∀ (ε:ℝ) (μ:(k:ℕ) → ProbabilityMeasure (P k)), 0<ε →
  (∀ k, ∀ᵐ p ∂(D μ k), ∑ q, (p q:ℝ)=1) →
  (∀ k, ∀ᵐ p ∂(D μ k), ∀ a i, M k p (fun q => decide (q a=i))=1/6) →
  (∀ k, (D μ (k+1)).map (π k)=D μ k) →
  (∀ k (σ:Equiv.Perm (Fin k)), (D μ k).map (fun p q => p (q ∘ σ.symm))=D μ k) →
  (∀ k q i, ((D μ (k+1)).withDensity (fun p => ENNReal.ofReal (p (Fin.snoc q i):ℝ))).map (π k) = (D μ k).withDensity (fun p => ENNReal.ofReal ((p q:ℝ)/6))) →
  (∀ k (a:Fin k) (J:Finset (Fin 6)), J.card=3 → (D μ k).withDensity (fun _ => ENNReal.ofReal ε) ≤ ((D μ (k+1)).withDensity (fun p =>
    let b (q:Fin (k+1)→Fin 6) := decide (q a.castSucc∈J) == decide (q (Fin.last k)∈J)
    ENNReal.ofReal (min (M _ p b) (M _ p (fun q => !b q))))).map (π k)) →
  (∀ k q r, (∫ p, (p q:ℝ)*(p r:ℝ) ∂(D μ k)) = ∫ p, ∏ a, (p ![q a,r a]:ℝ) ∂(D μ 2)) →
  (∀ᵐ p ∂(D μ 3), ∀ e∈s 3 p 1 2, ∀ f∈s 3 p 2 0, ¬∃ g∈s 3 p 0 1, Disjoint (C e) (C f) ∧ Disjoint (C e) (C g) ∧ Disjoint (C f) (C g)) →
  (∀ i j, (∫ p, (p ![i,j]:ℝ) ∂(D μ 2))=1/36) →
  (D μ 2 {p | (∑ i, (p ![i,i]:ℝ))<1/6} ≠ 0) → cap μ {4060,5905,760,684}

def H2 : Prop := by
  classical
  exact
  let P := fun k : ℕ => (Fin k → Fin 6) → Set.Icc (0:ℝ) 1
  let M := fun k (p:P k) (b:(Fin k→Fin 6)→Bool) => ∑ q ∈ univ.filter (fun q => b q), (p q:ℝ)
  let π := fun k (p:P (k+1)) (q:Fin k→Fin 6) => (⟨min 1 (∑ i, (p (Fin.snoc q i):ℝ)),
    le_min zero_le_one (sum_nonneg fun i _ => (p (Fin.snoc q i)).2.1), min_le_left _ _⟩ : Set.Icc (0:ℝ) 1)
  let s := fun k (p:P k) (a b:Fin k) => univ.filter fun (i,j) => i<j ∧
    (0<M k p (fun q => decide (q a=i ∧ q b=j)) ∨ 0<M k p (fun q => decide (q a=j ∧ q b=i)))
  let C := fun e : Fin 6 × Fin 6 => ({e.1,e.2} : Finset (Fin 6))
  let D := fun (μ:∀ k, ProbabilityMeasure (P k)) k => (μ k:Measure (P k))
  let cap := fun μ (C:Finset (BitVec 15)) =>
    ∀ᵐ p ∂(D μ 2), ∃ z∈C, ∃ σ:Equiv.Perm (Fin 6), ∀ i j, i<j →
      !z.getLsbD ((![0,5,9,12,14,15] : Fin 6→ℕ) i+(j.val-(i.val+1))) →
        (p ![σ i,σ j]:ℝ)+(p ![σ j,σ i]:ℝ)=0
  ∀ (ε:ℝ) (μ:(k:ℕ) → ProbabilityMeasure (P k)), 0<ε →
  (∀ k, ∀ᵐ p ∂(D μ k), ∑ q, (p q:ℝ)=1) →
  (∀ k, ∀ᵐ p ∂(D μ k), ∀ a i, M k p (fun q => decide (q a=i))=1/6) →
  (∀ k, (D μ (k+1)).map (π k)=D μ k) →
  (∀ k (σ:Equiv.Perm (Fin k)), (D μ k).map (fun p q => p (q ∘ σ.symm))=D μ k) →
  (∀ k q i, ((D μ (k+1)).withDensity (fun p => ENNReal.ofReal (p (Fin.snoc q i):ℝ))).map (π k) = (D μ k).withDensity (fun p => ENNReal.ofReal ((p q:ℝ)/6))) →
  (∀ k (a:Fin k) (J:Finset (Fin 6)), J.card=3 → (D μ k).withDensity (fun _ => ENNReal.ofReal ε) ≤ ((D μ (k+1)).withDensity (fun p =>
    let b (q:Fin (k+1)→Fin 6) := decide (q a.castSucc∈J) == decide (q (Fin.last k)∈J)
    ENNReal.ofReal (min (M _ p b) (M _ p (fun q => !b q))))).map (π k)) →
  (∀ k q r, (∫ p, (p q:ℝ)*(p r:ℝ) ∂(D μ k)) = ∫ p, ∏ a, (p ![q a,r a]:ℝ) ∂(D μ 2)) →
  (∀ᵐ p ∂(D μ 3), ∀ e∈s 3 p 1 2, ∀ f∈s 3 p 2 0, ¬∃ g∈s 3 p 0 1, Disjoint (C e) (C f) ∧ Disjoint (C e) (C g) ∧ Disjoint (C f) (C g)) →
  (∀ i j, (∫ p, (p ![i,j]:ℝ) ∂(D μ 2))=1/36) →
  (D μ 2 {p | (∑ i, (p ![i,i]:ℝ))<1/6} ≠ 0) → cap μ {4060,5905,760,684} → cap μ {662,684,920,1880,632}

def H3 : Prop := by
  classical
  exact
  let P := fun k : ℕ => (Fin k → Fin 6) → Set.Icc (0:ℝ) 1
  let M := fun k (p:P k) (b:(Fin k→Fin 6)→Bool) => ∑ q ∈ univ.filter (fun q => b q), (p q:ℝ)
  let π := fun k (p:P (k+1)) (q:Fin k→Fin 6) => (⟨min 1 (∑ i, (p (Fin.snoc q i):ℝ)),
    le_min zero_le_one (sum_nonneg fun i _ => (p (Fin.snoc q i)).2.1), min_le_left _ _⟩ : Set.Icc (0:ℝ) 1)
  let s := fun k (p:P k) (a b:Fin k) => univ.filter fun (i,j) => i<j ∧
    (0<M k p (fun q => decide (q a=i ∧ q b=j)) ∨ 0<M k p (fun q => decide (q a=j ∧ q b=i)))
  let C := fun e : Fin 6 × Fin 6 => ({e.1,e.2} : Finset (Fin 6))
  let D := fun (μ:∀ k, ProbabilityMeasure (P k)) k => (μ k:Measure (P k))
  let cap := fun μ (C:Finset (BitVec 15)) =>
    ∀ᵐ p ∂(D μ 2), ∃ z∈C, ∃ σ:Equiv.Perm (Fin 6), ∀ i j, i<j →
      !z.getLsbD ((![0,5,9,12,14,15] : Fin 6→ℕ) i+(j.val-(i.val+1))) →
        (p ![σ i,σ j]:ℝ)+(p ![σ j,σ i]:ℝ)=0
  ∀ (ε:ℝ) (μ:(k:ℕ) → ProbabilityMeasure (P k)), 0<ε →
  (∀ k, ∀ᵐ p ∂(D μ k), ∑ q, (p q:ℝ)=1) →
  (∀ k, ∀ᵐ p ∂(D μ k), ∀ a i, M k p (fun q => decide (q a=i))=1/6) →
  (∀ k, (D μ (k+1)).map (π k)=D μ k) →
  (∀ k (σ:Equiv.Perm (Fin k)), (D μ k).map (fun p q => p (q ∘ σ.symm))=D μ k) →
  (∀ k q i, ((D μ (k+1)).withDensity (fun p => ENNReal.ofReal (p (Fin.snoc q i):ℝ))).map (π k) = (D μ k).withDensity (fun p => ENNReal.ofReal ((p q:ℝ)/6))) →
  (∀ k (a:Fin k) (J:Finset (Fin 6)), J.card=3 → (D μ k).withDensity (fun _ => ENNReal.ofReal ε) ≤ ((D μ (k+1)).withDensity (fun p =>
    let b (q:Fin (k+1)→Fin 6) := decide (q a.castSucc∈J) == decide (q (Fin.last k)∈J)
    ENNReal.ofReal (min (M _ p b) (M _ p (fun q => !b q))))).map (π k)) →
  (∀ k q r, (∫ p, (p q:ℝ)*(p r:ℝ) ∂(D μ k)) = ∫ p, ∏ a, (p ![q a,r a]:ℝ) ∂(D μ 2)) →
  (∀ᵐ p ∂(D μ 3), ∀ e∈s 3 p 1 2, ∀ f∈s 3 p 2 0, ¬∃ g∈s 3 p 0 1, Disjoint (C e) (C f) ∧ Disjoint (C e) (C g) ∧ Disjoint (C f) (C g)) →
  (∀ i j, (∫ p, (p ![i,j]:ℝ) ∂(D μ 2))=1/36) →
  cap μ {662,684,920,1880,632} → ¬ (D μ 2 {p | (∑ i, (p ![i,i]:ℝ))<1/6} ≠ 0)

theorem main : H1 → H2 → H3 → OMA.R_erdos_811_R1_H2_R1.H3 := by
  intro initial extensions final ε μ hε h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ low
  have first := initial ε μ hε h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ low
  have last := extensions ε μ hε h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ low first
  exact final ε μ hε h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ last low

end OMA.R_erdos_811_R1_H2_R1_H3_R1
