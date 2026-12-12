import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumGaussianIntegral
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.BoundedInductTactic

/-! Denominator one is preserved by each step of the actual Gaussian
rational Horner remainder recurrence. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumGaussianIntegralRemainder

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalLinearProduct (padded padded_inside padded_outside)
open GaussianRationalMonicCompanion (companionY companion_lookup lead)
open GaussianRationalMonicReduction (constant singleton singleton_length singleton_lookup remainderNext subst_remainderNext
  remainder subst_remainder remainder_length remainder_zero remainder_succ reducedRemainder)
open GaussianRationalPolynomialBuffers (zeros subst_zeros zeros_lookup added_lookup pad_leading pad_tail)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length subst_length)
open TerminalVacuumGaussianIntegral (integer subst_integer entries subst_entries integer_congr zero_integral
  sum_integer product_integer difference_integer entry_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem entries_congr {C E D : PTm n} (e : Γ ⊢[PRAAx] C ≐ E)
    (integerE : Γ ⊢[PRAAx] entries E D) : Γ ⊢[PRAAx] entries C D := by
  unfold entries
  ipra_enter [hi] with [e,integerE] using [subst_entries,subst_integer,subst_entry]
  ipra_scope i sh Δ
  exact integer_congr (entry_congr e (.eqRefl i)) (entry_at (sh E) (sh D) i integerE hi)

private theorem zeros_integral (D : PTm n) : Γ ⊢[PRAAx] entries (zeros D) D := by
  unfold entries
  ipra_enter [hi] using [subst_zeros,subst_integer,subst_entry]
  ipra_scope i sh Δ
  exact integer_congr (zeros_lookup (sh D) i hi) zero_integral

private theorem padded_integral (C D i : PTm n) (h : Γ ⊢[PRAAx] entries C D) :
    Γ ⊢[PRAAx] integer (padded C D i) := by
  ipra_cases (lt_or_le i D) as [inside,outside] with [h]
  · exact integer_congr (padded_inside C D i inside) (entry_at C D i h inside)
  · exact integer_congr (padded_outside C D i outside) zero_integral

private theorem constant_integral (a D i : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i D)
    (ha : Γ ⊢[PRAAx] integer a) : Γ ⊢[PRAAx] integer (entry (constant a D) i) := by
  have bound := Order.le_of_lt_succ (lt_congr (.eqRefl _) (Common.pos_of_one_le hD) hi)
  ipra_cases (lt_or_le i (pred D)) as [before,last] with [bound,ha]
  · exact integer_congr (pad_leading (singleton a) (pred D) i before) zero_integral
  · have atLast : _ ⊢[PRAAx] i ≐ pred D+zero :=
      (le_antisymm bound last).eqTrans (add_zero _).eqSymm
    have start : le (pred D) i :: Γ ⊢[PRAAx] lt zero (length (singleton a)) := lt_congr (.eqRefl zero) (singleton_length a).eqSymm (Order.lt_succ_of_le (le_refl zero))
    have read := (entry_congr (.eqRefl (constant a D)) atLast).eqTrans (pad_tail (singleton a) (pred D) zero start)
    exact integer_congr (read.eqTrans (singleton_lookup a)) ha

private theorem next_at (P R D a i : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] length P ≐ succ D) (hR : Γ ⊢[PRAAx] length R ≐ D)
    (iP : Γ ⊢[PRAAx] entries P (succ D)) (iR : Γ ⊢[PRAAx] entries R D) (ia : Γ ⊢[PRAAx] integer a)
    (hi : Γ ⊢[PRAAx] lt i D) : Γ ⊢[PRAAx] integer (entry (remainderNext P R D a) i) := by
  have leadInt : Γ ⊢[PRAAx] integer (lead R) :=
    entry_at R D zero iR (lt_of_lt_of_le (Order.lt_succ_of_le (le_refl zero)) hD)
  have fInt := entry_at P (succ D) (succ i) iP ((succ_monus_succ _ _).eqTrans hi)
  have companion := integer_congr (companion_lookup P R D i hP hR hi)
    (difference_integer _ _ (padded_integral R D (succ i) iR) (product_integer _ _ leadInt fInt))
  exact integer_congr (added_lookup (companionY P R D) (constant a D) D i hi)
    (sum_integer _ _ companion (constant_integral a D i hD hi ia))

private theorem next_integral (P R D a : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] length P ≐ succ D) (hR : Γ ⊢[PRAAx] length R ≐ D)
    (iP : Γ ⊢[PRAAx] entries P (succ D)) (iR : Γ ⊢[PRAAx] entries R D) (ia : Γ ⊢[PRAAx] integer a) :
    Γ ⊢[PRAAx] entries (remainderNext P R D a) D := by
  unfold entries
  ipra_enter [hi] with [hD,hP,hR,iP,iR,ia] using [subst_remainderNext,subst_entries,subst_integer,subst_entry,subst_length,one]
  ipra_scope i sh Δ
  exact next_at (sh P) (sh R) (sh D) (sh a) i hD hP hR iP iR ia hi

def invariant (P S D L j : PTm n) : Fm PTm n := le j L ⟶ entries (remainder P S D j) D

ipra_subst invariant [subst_entries,subst_remainder]

private theorem stage_step (P S D L j : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (iP : Γ ⊢[PRAAx] entries P (succ D)) (iS : Γ ⊢[PRAAx] entries S L)
    (ih : Γ ⊢[PRAAx] invariant P S D L j) : Γ ⊢[PRAAx] invariant P S D L (succ j) := by
  unfold invariant
  ipra_enter [hj] with [hD,hP,iP,iS,ih]
  have prev := ih.impE (le_trans (le_succ_self j) hj)
  have source := entry_at S L j iS (lt_of_lt_of_le (Order.lt_succ_of_le (le_refl j)) hj)
  exact entries_congr (remainder_succ P S D j)
    (next_integral P (remainder P S D j) D (entry S j) hD hP (remainder_length P S D j) iP prev source)

/-- The original monic reduction of Gaussian integers has denominator
one in both components of every returned coefficient. -/
theorem reduced_integral (P S D N : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (iP : Γ ⊢[PRAAx] entries P (succ D)) (iS : Γ ⊢[PRAAx] entries S (succ N)) :
    Γ ⊢[PRAAx] entries (reducedRemainder P S D N) D := by
  let L := succ N
  have all (j : PTm n) : Γ ⊢[PRAAx] invariant P S D L j := by
    ipra_binduct j
    · exact .impI ((entries_congr (remainder_zero P S D) (zeros_integral D)).wk)
    · ipra_step [ih] with [hD,hP,iP,iS] using [L,subst_invariant,subst_entries,subst_length,one]
      ipra_scope j sh Δ
      exact stage_step (sh P) (sh S) (sh D) (sh L) j hD hP iP iS ih
  exact (all (succ N)).impE (le_refl _)

#print axioms reduced_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumGaussianIntegralRemainder
