import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSplitBudget
import IPRADerivations.Foundations.WeightedBezoutMaximum

/-! # A single inequality for two signed prime budgets

All weighted sums are multiples of the gcd of the weights.
Use the largest multiple affordable in the first budget. A Bézout
combination realizes this value, including the all-zero case. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra


open LeanProofs.IPRA.Foundations.WeightedBezout (best capacity best_value capacity_fits optimal)

variable {Γ : List (Fm PTm 1)} (s : Scale) (u : PTm 1) (T : ZT 1) (H : PTm 1) (J : ZT 1)

def affordable (s : Scale) (H : PTm 1) :=
  capacity s.w s.N (s.K*s.U) (s.K*s.c*H)

def allocation (s : Scale) (H : PTm 1) :=
  best s.w s.N (s.K*s.U) (s.K*s.c*H)

def fitsTotal :=
  zle (ZT.ofNat (s.K*s.U)*T)
    (ZT.ofNat (s.K*s.c)*J + ZT.ofNat (u*s.K*s.U*affordable s H))

theorem fits_of_split (A : ZB)
    (paid : Γ ⊢[PRAAx] splitBudget s u T (total s A) (ZT.ofNat H) J) :
    Γ ⊢[PRAAx] fitsTotal s u T H J := by
  unfold splitBudget at paid
  unfold fitsTotal
  ipra_cases (zero_or_succ (s.K*s.U)) as [off,on] with [paid]
  · ipra_zle zsl paid.andE₂ with
      𝔞 u*(𝔞 (affordable s H)-ZT.toZ _ (total s A))*natEq off
  · have cmp : _ ⊢[PRAAx] zle (total s A) (ZT.ofNat (affordable s H)) :=
      optimal s.w s.N (s.K*s.U) (s.K*s.c*H) A (Common.one_le_of_pos on)
        (by change _ ⊢[PRAAx] zle (ZT.ofNat (s.K*s.U)*total s A) (ZT.ofNat (s.K*s.c*H))
            ipra_zle zsl paid.andE₁)
    ipra_zle zsl paid.andE₂ + 𝔞 (u*s.K*s.U)*zsl cmp

theorem split_of_fits (paid : Γ ⊢[PRAAx] fitsTotal s u T H J) :
    Γ ⊢[PRAAx] splitBudget s u T (total s (allocation s H)) (ZT.ofNat H) J := by
  have eq : Γ ⊢[PRAAx] ZT.eq (total s (allocation s H)) (ZT.ofNat (affordable s H)) :=
    best_value s.w s.N (s.K*s.U) (s.K*s.c*H)
  have cap : Γ ⊢[PRAAx] le (s.K*s.U*affordable s H) (s.K*s.c*H) :=
    capacity_fits s.w s.N (s.K*s.U) (s.K*s.c*H)
  unfold fitsTotal at paid
  refine .andI ?_ ?_
  · ipra_zle sl cap with -𝔞 (s.K*s.U)*ZT.toZ_eq eq
  · ipra_zle zsl paid with 𝔞 (u*s.K*s.U)*ZT.toZ_eq eq

theorem fits_smaller {T' : ZT 1} (small : Γ ⊢[PRAAx] zle T' T)
    (paid : Γ ⊢[PRAAx] fitsTotal s u T H J) :
    Γ ⊢[PRAAx] fitsTotal s u T' H J := by
  unfold fitsTotal at paid ⊢
  ipra_zle zsl paid + 𝔞 (s.K*s.U)*zsl small

theorem fits_iff_exists :
    (Γ ⊢[PRAAx] fitsTotal s u T H J) ↔
      ∃ A : ZB, Γ ⊢[PRAAx] splitBudget s u T (total s A) (ZT.ofNat H) J :=
  ⟨fun h => ⟨_,split_of_fits s u T H J h⟩,
    fun ⟨A,h⟩ => fits_of_split s u T H J A h⟩

#print axioms fits_of_split
#print axioms split_of_fits
#print axioms fits_smaller
#print axioms fits_iff_exists

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
