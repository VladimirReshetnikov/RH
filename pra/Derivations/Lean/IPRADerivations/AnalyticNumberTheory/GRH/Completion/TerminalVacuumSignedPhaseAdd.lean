import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootWrappedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseMod
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinFullTurnPeriod

/-! The original finite roots of unity multiply at the sum of two
arbitrary signed indices after reduction modulo the phase order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumSignedPhaseAdd

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (borrow residue remainder quotient subst_residue euclidean natural_divmod)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (wrapBudget root_sample_product_mod)
open CharacterMachinFullTurnPeriod (full_turn_sample_bound)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open TerminalVacuumSignedPhaseMod (same_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem reduced_natural (P r : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hr : Γ ⊢[PRAAx] lt r P) :
    Γ ⊢[PRAAx] remainder (ZT.ofNat r) P ≐ r := by
  have e := (div_mod_unique_at (Common.pos_of_one_le' P hP)
    (show Γ ⊢[PRAAx] r ≐ P*zero+r by ipra_ring) hr).andE₂
  have read : Γ ⊢[PRAAx] remainder (ZT.ofNat r) P ≐ residue r zero P := by
    change Γ ⊢[PRAAx] residue (rem r P) (rem zero P) P ≐ residue r zero P
    ipra_congr (residue (var 0) (var 1) (var 2) : PTm 3)
      with [e,rem_zero P,.eqRefl P] using [subst_residue]
  have b : Γ ⊢[PRAAx] borrow r zero ≐ zero :=
    (Common.congrSg (zero_monus r)).eqTrans Signum.sg_zero
  unfold residue at read
  exact read.eqTrans ((monus_zero _).eqTrans
    ((congrAdd (.eqRefl _) ((congrMul b (.eqRefl P)).eqTrans (zero_mul _))).eqTrans (add_zero _)))

/-- Natural indices have their original native remainder. -/
theorem remainder_nat (P g : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] remainder (ZT.ofNat g) P ≐ rem g P := by
  have read := natural_divmod g P hP
  have e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat g-ZT.ofNat (rem g P)) (ZT.ofNat P*ZT.ofNat (quo g P)) := by
    ipra_lc natEq read.andE₁
  exact (same_residue P _ _ _ hP e).eqTrans (reduced_natural P _ hP read.andE₂)

/-- Negative indices use the reduced complementary digit, including
the zero remainder case. -/
theorem remainder_neg_nat (P g : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] remainder (-ZT.ofNat g) P ≐ rem (monus P (rem g P)) P := by
  let r := rem g P
  let w := monus P r
  have gDiv := natural_divmod g P hP
  have cut := eq_add_of_le (le_of_lt gDiv.andE₂)
  have e : Γ ⊢[PRAAx] ZT.eq (-ZT.ofNat g-ZT.ofNat w)
      (ZT.ofNat P*(-ZT.ofNat (quo g P)-ZT.ofNat one)) := by
    ipra_lc -natEq gDiv.andE₁+natEq cut
  exact (same_residue P _ _ _ hP e).eqTrans (remainder_nat P w hP)

/-- Reducing two signed indices separately, adding, and reducing once
more gives the same literal digit as adding them first. -/
theorem remainder_add (P : PTm n) (a b : ZT n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] remainder (a+b) P ≐ rem (remainder a P+remainder b P) P := by
  let x := remainder a P+remainder b P
  let r := rem x P
  let Q := quotient a P+quotient b P+ZT.ofNat (quo x P)
  have da := (euclidean a P hP).andE₁
  have db := (euclidean b P hP).andE₁
  have d := natural_divmod x P hP
  have e : Γ ⊢[PRAAx] ZT.eq ((a+b)-ZT.ofNat r) (ZT.ofNat P*Q) := by
    apply ZT.derive
    have ea := ZT.toZ_eq da
    have eb := ZT.toZ_eq db
    have ex := natEq d.andE₁
    simp only [Q,r,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_ofNat] at ea eb ⊢
    unfold x at *
    ipra_simps
    linear_combination ea+eb+ex
  exact (same_residue P (a+b) (ZT.ofNat r) Q hP e).eqTrans (reduced_natural P r hP d.andE₂)

def budget : PTm n := wrapBudget (num 3+pw (num 3) (num 8))
ipra_subst budget [wrapBudget,CharacterRootPhaseCutoffs.productBudget,pw]

/-- Wrapped multiplication uses the original full-turn estimate. -/
theorem phase_product (p P t : PTm n) (a b : ZT n) (hP : Γ ⊢[PRAAx] le one P)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (rootSample p P (remainder a P)) (rootSample p P (remainder b P)))
      (rootSample p P (remainder (a+b) P)) budget (unit t) := by
  have e : Γ ⊢[PRAAx] rootSample p P (rem (remainder a P+remainder b P) P) ≐ rootSample p P (remainder (a+b) P) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl P,(remainder_add P a b hP).eqSymm] using [subst_rootSample]
  exact distance_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _)
    (root_sample_product_mod p P _ _ t _ hP (euclidean a P hP).andE₂ (euclidean b P hP).andE₂ late
      (full_turn_sample_bound p P t hP late))

#print axioms remainder_nat
#print axioms remainder_neg_nat
#print axioms remainder_add
#print axioms phase_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumSignedPhaseAdd
