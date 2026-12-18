import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeHeight

/-! # Exact elimination of the comparison row

For original charges A and a common signed contribution v B, choose the
residual A − v B. Its pointwise comparison is an identity, even if B
has negative entries. On logarithm columns the resulting single
weighted inequality is necessary for every admissible comparison row. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_refl)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalDeterminantProduct (primeMajorant weighted_column_le)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)} {s : Scale} {A B C : ZB} {a b H : ZT 1} {v M L : PTm 1}

def balancedCharges (A B : ZB) (v : PTm 1) := combine A (-B) v

def balancedBudget (s : Scale) (a : ZT 1) (A B : ZB) (v : PTm 1) (H : ZT 1) :=
  zle (ZT.ofNat (s.U*s.F*s.c)*a + ZT.ofNat (s.K*s.U)*total s A)
    (ZT.ofNat (s.K*s.c)*H + ZT.ofNat (s.K*s.U*v)*total s B)

theorem balanced_at {n : ℕ} {Δ : List (Fm PTm n)} (A B : ZB) (v : PTm 1) (i y : PTm n) :
    Δ ⊢[PRAAx] ZT.eq ((combine (balancedCharges A B v) B v).val i y) (A.val i y) := by
  apply ZT.derive
  unfold balancedCharges
  rw [ZT.toZ_eq (combine_at (combine A (-B) v) B v i y),ZT.toZ_add,
    ZT.toZ_eq (combine_at A (-B) v i y),ZT.toZ_add]
  change ZT.toZ Δ (A.val i y) + ZT.toZ Δ (ZT.ofNat (scalarAt v y)*(-B.val i y)) + _ = _
  rw [ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_mul]
  ring

theorem balanced_total (s : Scale) (A B : ZB) (v : PTm 1) :
    Γ ⊢[PRAAx] ZT.eq (total s (balancedCharges A B v)) (total s A - ZT.ofNat v*total s B) := by
  apply ZT.derive
  unfold balancedCharges
  rw [ZT.toZ_eq (total_combine s A (-B) v),ZT.toZ_add,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_mul,
    show ZT.toZ Γ (total s (-B)) = -ZT.toZ Γ (total s B) from
      ZB.toZ_sum_neg (weighted B s.w) s.N (var 0)]
  ring

theorem of_balanced (h : Γ ⊢[PRAAx] balancedBudget s a A B v H) :
    Γ ⊢[PRAAx] bound s a (balancedCharges A B v) H ⋏ zle a a ⋏
      primeMajorant A (combine (balancedCharges A B v) B v) s.N := by
  refine .andI ?_ (.andI (zle_refl _) ?_)
  · unfold balancedBudget at h
    unfold bound
    ipra_zle zsl h with -𝔞 (s.K*s.U)*ZT.toZ_eq (balanced_total s A B v)
  · unfold primeMajorant
    ipra_enter [_hi,_hp]
    ipra_zle 0 with ZT.toZ_eq (balanced_at A B v (var 0 : PTm 2) (var 1))

theorem balanced_of_comparison (hw : s.w = column M L)
    (h : Γ ⊢[PRAAx] bound s b C H) (arch : Γ ⊢[PRAAx] zle a b)
    (row : Γ ⊢[PRAAx] primeMajorant A (combine C B v) s.N) :
    Γ ⊢[PRAAx] balancedBudget s a A B v H := by
  have finite : Γ ⊢[PRAAx] zle (total s A) (total s (combine C B v)) := by
    unfold total
    rw [hw]
    exact weighted_column_le _ _ _ _ _ row
  unfold bound at h
  unfold balancedBudget
  ipra_zle zsl h + 𝔞 (s.U*s.F*s.c)*zsl arch + 𝔞 (s.K*s.U)*zsl finite with
    -𝔞 (s.K*s.U)*ZT.toZ_eq (total_combine s C B v)

#print axioms balanced_at
#print axioms balanced_total
#print axioms of_balanced
#print axioms balanced_of_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
