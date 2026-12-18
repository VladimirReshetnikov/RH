import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryEnergy
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryOrigin
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Norm

/-! # Signed primary transform of the Ramanujan sums

With the size and constancy tests on the irreducible labels, the
unscaled squared norm equals N times the group order times φ(p^N−1).
All arithmetic here takes place before the single final division. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (size subst_size)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (survivors)
open LeanProofs.IPRA.Foundations.SignedFiberSquares (sizes subst_sizes)
open LeanProofs.IPRA.Foundations.SignedGram (square)
open LeanProofs.IPRA.Combinatorics.FrameMoments (alternatingProduct sign_square)
open Totient (phi)
open Ramanujan (samples samples_at signed_zero sum_squares)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D W : PTm 2} {p N z K : PTm n}

def labels (D W : PTm 2) (p N z : PTm n) :=
  components D W p N z ⋏ starts D W p N z ⋏
    sizes (tag D W) D (size p N) (data p N z) ⋏ constantOn D W samples p N z

def transform (D W : PTm 2) := (table D W samples).cols

def mass (p N K : PTm n) := K * (reduced p (pred N) * reduced p (pred N))

ipra_subst labels [subst_components,subst_starts,subst_sizes,subst_size,subst_data,subst_constantOn]
ipra_subst mass [subst_reduced]

theorem ramanujan_norm (hn : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le one (size p N))
    (h : Γ ⊢[PRAAx] labels D W p N z) :
    Γ ⊢[PRAAx] ZT.eq ((square (transform D W)).sum (survivors p N one) (arguments p N z))
      (ZT.ofNat (N * survivors p N one * phi (size p N))) := by
  have a := transform_norm hn h.andE₁ h.andE₂.andE₂.andE₂ h.andE₂.andE₂.andE₁
  apply ZT.cancel_pos (Common.pos_of_one_le hl)
  apply ZT.derive
  refine (ZT.toZ_eq a).trans ?_
  rw [ZT.toZ_mul,ZT.toZ_eq (sum_squares hl)]
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

theorem ramanujan_origin (hn : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le one (size p N))
    (h : Γ ⊢[PRAAx] labels D W p N z) :
    Γ ⊢[PRAAx] ZT.eq ((transform D W).val zero (arguments p N z))
      (ZT.ofNat (phi (size p N)) * alternatingProduct p (pred N)) := by
  have a := transform_origin hn hl h.andE₁ h.andE₂.andE₂.andE₂ h.andE₂.andE₂.andE₁ h.andE₂.andE₁
  apply ZT.derive
  refine (ZT.toZ_eq a).trans ?_
  rw [samples_at,ZT.toZ_mul,ZT.toZ_eq (signed_zero hl),ZT.toZ_mul]

theorem alternating_square (p N : PTm n) :
    ZT.toZ Γ (alternatingProduct p N) ^ 2 = ZT.toZ Γ (ZT.ofNat (reduced p N * reduced p N)) := by
  unfold alternatingProduct
  rw [ZT.toZ_mul,_root_.mul_pow,_root_.pow_two,← ZT.toZ_mul,ZT.toZ_eq (sign_square _)]
  simp [_root_.pow_two]

theorem scaled_origin (hn : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le one (size p N))
    (h : Γ ⊢[PRAAx] labels D W p N z) (a : Γ ⊢[PRAAx] phi (size p N) ≐ N*K) :
    Γ ⊢[PRAAx] ZT.eq (alternatingProduct p (pred N) * (transform D W).val zero (arguments p N z))
      (ZT.ofNat N * ZT.ofNat (mass p N K)) := by
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_eq (ramanujan_origin hn hl h),ZT.toZ_mul,_root_.mul_left_comm,
    ← _root_.pow_two,alternating_square]
  simp only [mass,ZT.toZ_mul,ZT.toZ_ofNat,natEq a,Q.mk_mul,map_mul,_root_.mul_assoc]

theorem scaled_norm (hn : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le one (size p N))
    (h : Γ ⊢[PRAAx] labels D W p N z) (a : Γ ⊢[PRAAx] phi (size p N) ≐ N*K) :
    Γ ⊢[PRAAx] ZT.eq (ZT.sq (alternatingProduct p (pred N)) *
      (square (transform D W)).sum (survivors p N one) (arguments p N z))
      (ZT.ofNat (N*N) * ZT.ofNat (survivors p N one * mass p N K)) := by
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_sq,alternating_square,ZT.toZ_eq (ramanujan_norm hn hl h)]
  simp only [mass,ZT.toZ_mul,ZT.toZ_ofNat,natEq a,Q.mk_mul,map_mul]
  ring

#print axioms scaled_origin
#print axioms scaled_norm

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
