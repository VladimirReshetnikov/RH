import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSpecialization
import IPRADerivations.Foundations.SignedWeightedNatural

/-! # Finite charges with an additional natural prime row

If the excess at each prime is bounded by the row divided by S, the
row costs exactly its weighted sum times U/S. The normalization c of
the target height need not be divisible by S. -/

set_option autoImplicit false
set_option maxHeartbeats 840000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_congr)
open LeanProofs.IPRA.Foundations.SignedWeightedNatural (natural_weight signed_nat_val)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open GRH.TerminalDeterminantProduct (primeMajorant weighted_column_le weighted_value)
open GRH.TerminalGainCopies (copies repeated constant_at)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainPrice (at_variable at_shift)
open GRH.TerminalGainWeight (column)
open Primes (prime)

variable {Γ : List (Fm PTm 1)} {s : Scale} {A B : ZB} {M L S E T : PTm 1} {H : ZT 1}

def excess (s : Scale) (A B : ZB) (f : PTm 2) (S : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift s.N) ⟶ prime (var 0) ⟶
    zle (ZT.ofNat (Syn.shift S)*(A.val (var 0) (var 1)-B.val (var 0) (var 1)))
      (ZT.ofNat (Syn.shift s.c*inst2 f (var 0) (var 1))))

theorem excess_total {f : PTm 2} (hw : s.w = column M L)
    (h : Γ ⊢[PRAAx] excess s A B f S) :
    Γ ⊢[PRAAx] zle (ZT.ofNat S*(total s A-total s B))
      (ZT.ofNat (s.c*ap2 (sumF (f*s.w)) s.N (var 0))) := by
  let C := combine (copies B S) (ZB.ofNat f) s.c
  have cmp : Γ ⊢[PRAAx] primeMajorant (copies A S) C s.N := by
    unfold primeMajorant
    ipra_enter [hi,hp]
    have localFee := (h.allOpen.wk.wk.impE hi).impE hp
    refine zle_congr rfl (ZT.toZ_eq (combine_at _ _ _ _ _)).symm ?_
    refine zle_of_comb (zsl localFee) ?_ (by znn)
    simp only [copies,ZT.toZ_add,weighted_value,constant_at,signed_nat_val]
    simp only [at_shift]
    ipra_close
  have t : Γ ⊢[PRAAx] zle (total s (copies A S)) (total s C) := by
    unfold total
    rw [hw]
    exact weighted_column_le _ _ _ _ _ cmp
  have fa := repeated (Γ := Γ) A s.w S s.N (var 0)
  have fb := repeated (Γ := Γ) B s.w S s.N (var 0)
  rw [at_variable] at fa fb
  refine zle_of_comb (zsl t) ?_ (by znn)
  unfold C
  rw [zsl_def,ZT.toZ_eq (total_combine _ _ _ _)]
  simp only [ZT.toZ_add,ZT.toZ_mul,total,ZT.toZ_eq fa,ZT.toZ_eq fb,
    natural_weight]
  ipra_close

theorem with_excess {f : PTm 2} (hw : s.w = column M L)
    (hu : s.U = S*E)
    (base : Γ ⊢[PRAAx] bound s (ZT.ofNat zero) B H)
    (units : Γ ⊢[PRAAx] ap2 (sumF (f*s.w)) s.N (var 0) ≐ T)
    (h : Γ ⊢[PRAAx] excess s A B f S) :
    Γ ⊢[PRAAx] bound s (ZT.ofNat zero) A (H+ZT.ofNat (E*T)) := by
  have cmp := excess_total hw h
  unfold bound at base ⊢
  rw [hu] at base ⊢
  ipra_zle zsl base + 𝔞 (s.K*E)*zsl cmp with -𝔞 (s.K*E*s.c)*natEq units

theorem index_units {f : PTm 2} (m : PTm 1)
    (units : Γ ⊢[PRAAx] ap2 (sumF (f*s.w)) s.N (var 0) ≐ T) :
    indexed Γ m ⊢[PRAAx] ap2 (sumF (sndB f*s.index.w)) s.index.N (var 0) ≐ atIndex T := by
  have a := at_index m units
  rw [Fm.subst_eq,subst_ap2,Syn.subst_var] at a
  refine Prf.eqTrans ?_ a
  ipra_sum_congr [_hi]
  simp only [Scale.index,inst2_mul,inst2_sndB]
  exact .eqRefl _

#print axioms excess_total
#print axioms with_excess
#print axioms index_units

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
