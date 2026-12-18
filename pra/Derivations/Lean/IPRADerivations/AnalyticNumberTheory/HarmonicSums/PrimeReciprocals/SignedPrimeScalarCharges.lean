import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeScalarLevel

/-! # Signed charges from a single list of rational scalars

The same multiplier hᵢ now corrects tᵢ directly. Thus the charge stored
on the row is -S vₚ(tᵢ hᵢ), with no normalization matrices or quotients
left to evaluate. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.ScalarLevel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.Foundations.SignedWeightedColumns (pack packed_at)
open PolynomialBisection (zle_congr zle_refl)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide divide_of_product multiply_one_right multiply_rationalEq_congr
  rationalEq_of_eq rationalEq_recode rationalEq_refl rationalEq_trans rationalEq_symm)
open RationalGaussianEmbedding (scalarOne)
open RationalLiftCompression (Lift)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalPrimeValuation (value subst_value)
open RationalPrimeValuationOrder (value_one)

variable {Γ : List (Fm PTm 1)} {v m N : PTm 1} {read test : Fm PTm 2}
  (X : ScalarLevel) (W : LiftComparison)

/-- Only the lift multiplier and its parameter are read in the scalar comparison. -/
def comparison (L : Lift 2) (u : PTm 1) : LiftComparison :=
  ⟨X.model.fiber,X.unit.model.fiber,L,⟨zero,zero,zero,zero,zero,zero,zero,zero⟩,zero,u,
    ⟨scalarOne,scalarOne,scalarOne,X.key,X.key,u⟩⟩

def directCharge (M : PTm 2) (u S : PTm 1) : ZT 3 :=
  let i : PTm 3 := var 0
  let t := inst2 X.T i (Syn.shift X.key)
  let h := inst2 M i (Syn.shift (Syn.shift u))
  Neg.neg (ZT.ofNat (Syn.shift (Syn.shift S))*value (var 1) (multiply t h))

def directRows (M : PTm 2) (u S : PTm 1) : ZB := pack (X.directCharge M u S)

def charge (S : PTm 1) := X.directCharge W.L.factor W.u S

def rows (S : PTm 1) := X.directRows W.L.factor W.u S

def levels (v m N : PTm 1) (read test : Fm PTm 2) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶ X.required v m ⋏ read ⋏ test)

private theorem cancel_unit {n : ℕ} {Δ : List (Fm PTm n)} {x t : PTm n}
    (h : Δ ⊢[PRAAx] x ≐ divide t scalarOne) {a b : PTm n} (e : Δ ⊢[PRAAx] rationalEq a b) :
    Δ ⊢[PRAAx] multiply x a ≐ multiply t b :=
  multiply_rationalEq_congr (rationalEq_trans (rationalEq_of_eq h)
    (divide_of_product (value_one two prime_two).andE₁
      (rationalEq_symm (rationalEq_trans (rationalEq_of_eq (multiply_one_right _))
        (rationalEq_recode _))))) e

private theorem shifted_pair :
    Syn.shift (pairT (var 0 : PTm 2) (var 1)) = pairT (var 1) (var 2) := by
  simp only [Syn.shift,subst_pairT,Syn.subst_var]
  rfl

theorem charged_using (M : PTm 2) (S : PTm 1)
    (e : ∀ {Δ : List (Fm PTm 3)}, Δ ⊢[PRAAx] rationalEq
      (inst2 W.L.factor (var 0) (Syn.shift (Syn.shift W.u)))
      (inst2 M (var 0) (Syn.shift (Syn.shift W.u))))
    (hv : Γ ⊢[PRAAx] le one v)
    (h : Γ ⊢[PRAAx] X.levels v m N read test) :
    Γ ⊢[PRAAx] W.chargedLevels X.model X.unit.model (X.directRows M W.u S) v m S N read test := by
  dsimp only [LiftComparison.chargedLevels]
  ipra_enter [hi,hp] with [hv]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨hX,cmp,data⟩
  have hd := le_congr (.eqRefl _) hX.andE₁.eqSymm hv
  have left := X.model.canonical_tests (X.model_required hv hX)
  have right := X.unit.model.canonical_tests (X.unit.model_required hv (X.unit_required (m := m) hX.andE₁))
  refine .andI left.andE₁ (.andI right.andE₁ (.andI (rationalEq_refl _) (.andI cmp
    (.andI data (.andI left.andE₂ (.andI right.andE₂ (.allI (.impI ?_))))))))
  have eq := X.model.step_ratio X.unit.model
    ((X.model.initial_regular left.andE₁).allOpen.wk.impE Prf.hyp0)
    ((X.unit.model.initial_regular right.andE₁).allOpen.wk.impE Prf.hyp0)
    (right.andE₂.allOpen.wk.impE Prf.hyp0)
  have hdim := hd.shift
  simp only [Fm.shift,subst_le,PTm.subst_succ,PTm.subst_zero,subst_readAt] at hdim
  have e := cancel_unit (eq.eqTrans (X.step_ratio _ hdim.wk)) e
  rw [shifted_pair]
  ipra_rw [e] using [ZT.subst_neg,ZT.subst_mul,subst_value]
  exact zle_congr (ZT.toZ_eq (packed_at (X.directCharge M W.u S))) rfl (zle_refl _)

theorem charged (S : PTm 1) (hv : Γ ⊢[PRAAx] le one v)
    (h : Γ ⊢[PRAAx] X.levels v m N read test) :
    Γ ⊢[PRAAx] W.chargedLevels X.model X.unit.model (X.rows W S) v m S N read test :=
  X.charged_using W W.L.factor S (rationalEq_refl _) hv h

#print axioms charged_using
#print axioms charged

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.ScalarLevel
