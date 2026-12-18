import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeMultiplierMesh
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmTest

/-! # A binary size bound pays for the logarithm and the mesh

One additional binary digit is reserved for the finite sum. The
actual prime denominator may be smaller than the dyadic size bound. -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalLogarithmRate (under under_dyadic_ratio under_dyadic_scaled)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open RationalPrimeValuation (nonzero)
open RationalNormalForm (denominator_positive)
open RationalSupMetric (numeratorOf denominatorOf)

variable {Γ : List (Fm PTm 1)} {s : Scale} {M q X H : PTm 1}

def binaryPrice (s : Scale) (q H : PTm 1) :=
  nonzero q ⋏ lt (denominatorOf q) s.N ⋏
    le (zabs (numeratorOf q)*denominatorOf q) (pw two H)

theorem binary_price (ht : Γ ⊢[PRAAx] le one (s.U*s.F)) (hm : Γ ⊢[PRAAx] le H M)
    (paid : Γ ⊢[PRAAx] le (s.U*s.F*succ H) X)
    (h : Γ ⊢[PRAAx] binaryPrice s q H) :
    Γ ⊢[PRAAx] multiplierPrice s q M X (ZT.ofNat (s.U*s.F*H)) := by
  unfold binaryPrice at h
  ipra_rcases h as ⟨nz,cover,small⟩
  have den := denominator_positive (Γ := Γ) q
  have num := le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left _ den)) small
  have amount := le_trans num (le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right (pw two H) den))
  exact multiplierPrice_of_size (under_dyadic_ratio ht nz den amount (by ipra_zle 0))
    cover (le_trans small (pw_le_pw_exp Common.one_le_two hm)) (by ipra_zle sl paid)

variable {T c D β Z : PTm 1}

theorem digit_under (ht : Γ ⊢[PRAAx] le one T)
    (pay : Γ ⊢[PRAAx] le (T*Z) β)
    (small : Γ ⊢[PRAAx] le one D ⋏ le D (pw two (c*Z))) :
    Γ ⊢[PRAAx] under D one T (ZT.ofNat (c*β)) :=
  under_dyadic_scaled ht small.andE₁ small.andE₂ (by ipra_zle 𝔞 c*sl pay)

theorem indexed_binary_price (m : PTm 1) (ht : Γ ⊢[PRAAx] le one (s.U*s.F))
    (hz : Γ ⊢[PRAAx] le one Z) (hm : Γ ⊢[PRAAx] le (two*Z) M)
    (pay : Γ ⊢[PRAAx] le (s.U*s.F*Z) β)
    (small : indexed Γ m ⊢[PRAAx] binaryPrice s.index q (atIndex (pred (two*Z)))) :
    let H := atIndex (pred (two*Z))
    indexed Γ m ⊢[PRAAx] multiplierPrice s.index q (atIndex M) (atIndex (two*β))
      (ZT.ofNat (s.index.U*s.index.F*H)) := by
  intro H
  have pos := Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two hz)
  have enough : Γ ⊢[PRAAx] le (s.U*s.F*succ (pred (two*Z))) (two*β) :=
    le_congr (congrMul (.eqRefl _) pos) (.eqRefl _) (by ipra_le! with [pay])
  have mesh := le_trans (le_of_lt (Common.pred_lt pos)) hm
  refine binary_price ?_ ?_ ?_ small
  · simpa only [Scale.index,atIndex,scalarAt,subst_le,PTm.subst_mul,one,PTm.subst_succ,
      PTm.subst_zero] using at_index m ht
  · simpa only [H,atIndex,scalarAt,subst_le] using at_index m mesh
  · simpa only [H,Scale.index,atIndex,scalarAt,subst_le,PTm.subst_mul,PTm.subst_succ]
      using at_index m enough

#print axioms binary_price
#print axioms digit_under
#print axioms indexed_binary_price

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
