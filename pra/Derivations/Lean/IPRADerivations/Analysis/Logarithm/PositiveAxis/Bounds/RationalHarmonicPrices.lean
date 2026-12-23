import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicCancellation
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalProductNormalization
import IPRADerivations.Foundations.SignedSums

/-! # A table of signed logarithm prices for a family of positive ratios

Use the same positive integer as the approximation mesh and the scale
of the integer price. Reserve one real unit for rounding the ratio. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open RationalProductNormalization (positiveRatios)

variable {n : ℕ} {Γ : List (Fm PTm 1)} (a b : PTm 2) (D : PTm 1)

def harmonicPrices : ZB :=
  let t := ZT.ofNat (Syn.shift D) + harmonicCeiling a b (Syn.shift D) (Syn.shift D)
  ⟨t.pos,t.neg⟩

theorem harmonicPrices_at (i y : PTm n) :
    let d := Syn.subst (fun _ => y) D
    (harmonicPrices a b D).val i y =
      ZT.ofNat d + harmonicCeiling (inst2 a i y) (inst2 b i y) d d := by
  intro d
  have read : Syn.subst ![i,y] (Syn.shift D) = d := by
    rw [Syn.subst_shift]
    unfold d
    congr 1
    funext j
    fin_cases j
    rfl
  change (ZT.ofNat (Syn.shift D) + harmonicCeiling a b (Syn.shift D) (Syn.shift D)).subst ![i,y] = _
  rw [ZT.subst_add,ZT.subst_ofNat,subst_harmonicCeiling,read]
  rfl

theorem harmonicPrices_under (N : PTm 1)
    (hd : Γ ⊢[PRAAx] le one D) (pos : Γ ⊢[PRAAx] positiveRatios a b N (var 0)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      under (inst2 a (var 0) (Syn.shift (var 0))) (inst2 b (var 0) (Syn.shift (var 0)))
        (Syn.shift D) ((harmonicPrices a b D).val (var 0) (var 1)-ZT.ofNat (Syn.shift D))) := by
  ipra_enter [hi] with [hd]
  have ok := pos.allOpen.wk.impE hi
  refine under_weaken hd (under_harmonic_ceiling hd hd ok.andE₁ ok.andE₂) ?_
  have read : (harmonicPrices a b D).val (var 0) (var 1) =
      ZT.ofNat (Syn.shift D)+harmonicCeiling a b (Syn.shift D) (Syn.shift D) := by
    simp only [harmonicPrices,ZB.val,inst2_vars]
  rw [read,inst2_vars,inst2_vars]
  ipra_zle [Syn.shift] 0

#print axioms harmonicPrices_at
#print axioms harmonicPrices_under

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
