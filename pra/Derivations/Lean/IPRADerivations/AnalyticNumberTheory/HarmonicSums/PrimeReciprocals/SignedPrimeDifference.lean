import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePositive
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTransfer

/-! # A single error allowance for all finite comparisons

Apply the product formula with the difference of the proposed charges
and the original signed row. The mesh pays for the original row, and
twice the finite price covers the mass of the new nonnegative charges.
No bound on the digits of the common multiplier enters this allowance.
-/

set_option autoImplicit false
set_option maxHeartbeats 860000

namespace LeanProofs.IPRA.AnalyticNumberTheory

open_ipra
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (value)
open Primes (prime)

namespace GRH.TerminalDeterminantProduct

variable {n : ℕ}

def localBounds (a R : ZB) (q S N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    zle (a.val (var 0) (Syn.shift x))
      (R.val (var 0) (Syn.shift x)+ZT.ofNat (Syn.shift S)*value (var 0) (Syn.shift q)))

end GRH.TerminalDeterminantProduct

namespace SignedPrimeHeight

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Products (fact)
open RationalLogarithmRate (under)
open RationalSupMetric (numeratorOf denominatorOf)
open GRH.TerminalGainWeight (column column_reads upperBounds size size_add size_neg
  unsignedRows mass_of_unsigned)
open GRH.TerminalGainPrice (at_variable)
open GRH.TerminalDeterminantProduct (primeMajorant localBounds)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)

theorem difference_at {n : ℕ} {Δ : List (Fm PTm n)} (A B : ZB) (p x : PTm n) :
    Δ ⊢[PRAAx] ZT.eq ((B + -A).val p x) (B.val p x - A.val p x) := by
  apply ZT.derive
  rw [ZT.toZ_sub]
  change ZT.toZ Δ (ZB.mk (addBody B.pos A.neg) (addBody B.neg A.pos) |>.val p x) = _
  simp only [ZB.toZ_val,inst2_addBody,Q.mk_add,map_add]
  ring

theorem difference_upper {n : ℕ} {Δ : List (Fm PTm n)} {N x q S : PTm n} {A B : ZB}
    (cover : Δ ⊢[PRAAx] lt (denominatorOf q) N)
    (h : Δ ⊢[PRAAx] localBounds A B q S N x) :
    Δ ⊢[PRAAx] upperBounds (B + -A) N x q S one := by
  apply upper_of_cover cover
  ipra_enter [hi,hp]
  have a := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_zle [one,Syn.shift] zsl a with ZT.toZ_eq (difference_at A B (var 0) (Syn.shift x))

variable {Γ : List (Fm PTm 1)} {s : Scale} {A B : ZB} {q M L E : PTm 1} {a ζ H : ZT 1}

theorem difference_combine (A B : ZB) (N : PTm 1) :
    Γ ⊢[PRAAx] primeMajorant (combine A (B + -A) one) B N := by
  unfold primeMajorant
  ipra_enter [_hi,_hp]
  ipra_scope i sh Δ
  have e := combine_at (Δ := Δ) A (B + -A) one (var 0 : PTm 2) (var 1)
  simp only [scalarAt,one,PTm.subst_succ,PTm.subst_zero] at e
  ipra_zle [one] 0 with -ZT.toZ_eq e - ZT.toZ_eq (difference_at (Δ := Δ) A B (var 0) (var 1))

theorem allowance_of_total (hw : s.w = column M L) (hf : s.F = fact L)
    (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (hB : Γ ⊢[PRAAx] unsignedRows B s.N (var 0))
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (s.U*s.F*size A s.N (var 0)) + ZT.ofNat (two*s.U)*total s B)
      (ZT.ofNat (s.c*M*E))) :
    Γ ⊢[PRAAx] allowance s (B + -A) one M E := by
  have logs := column_reads (Γ := Γ) M L s.N (var 0 : PTm 1)
  rw [at_variable,at_variable,← hw] at logs
  have w := mass_of_unsigned B s.w hm hl hB logs
  rw [← hf] at w
  unfold allowance
  ipra_rw [size_add B (-A) _ _,size_neg A _ _]
  unfold total at h
  have z : Γ ⊢[PRAAx] zle
      (ZT.ofNat (s.U*one*s.F*(size B s.N (var 0)+size A s.N (var 0))))
      (ZT.ofNat (s.c*M*E)) := by
    ipra_zle 𝔞 s.U*zsl w + zsl h
  exact le_congr (add_zero _) (add_zero _) z

theorem allowance_of_mesh (hw : s.w = column M L) (hf : s.F = fact L)
    (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (hc : Γ ⊢[PRAAx] le one s.c)
    (mesh : Γ ⊢[PRAAx] le (two*size A s.N (var 0)) M)
    (hB : Γ ⊢[PRAAx] unsignedRows B s.N (var 0))
    (low : Γ ⊢[PRAAx] le (s.U*s.F) E)
    (high : Γ ⊢[PRAAx] zle (ZT.ofNat (num 4*s.U)*total s B) (ZT.ofNat (s.c*M*E))) :
    Γ ⊢[PRAAx] allowance s (B + -A) one M E := by
  apply allowance_of_total hw hf hm hl hB
  apply PolynomialBisection.zle_scale_cancel (c := two) (le_succ_self one)
  ipra_zle zsl high + 𝔞 (s.U*s.F)*sl mesh + 𝔞 M*sl low + 𝔞 (M*E)*sl hc

theorem transfer_difference (hw : s.w = column M L) (hf : s.F = fact L)
    (hd : Γ ⊢[PRAAx] le one s.K) (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) s.K ζ)
    (cover : Γ ⊢[PRAAx] lt (denominatorOf q) s.N)
    (h : Γ ⊢[PRAAx] localBounds A B q s.c s.N (var 0))
    (pay : Γ ⊢[PRAAx] allowance s (B + -A) one M E)
    (price : Γ ⊢[PRAAx] bound s (a+ζ) B H) :
    Γ ⊢[PRAAx] bound s a A (H+ZT.ofNat E) :=
  transfer hw hf hd hm hl arch (difference_upper cover h) pay (difference_combine A B s.N) price

#print axioms allowance_of_mesh
#print axioms transfer_difference
#print axioms difference_upper
#print axioms difference_combine
#print axioms allowance_of_total

end SignedPrimeHeight
end LeanProofs.IPRA.AnalyticNumberTheory
