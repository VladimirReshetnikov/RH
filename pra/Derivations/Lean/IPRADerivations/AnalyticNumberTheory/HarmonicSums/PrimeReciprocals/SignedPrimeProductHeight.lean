import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeIntegral
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalFinitePrescribed

/-! # One rational product in place of the weighted prime sum

The exponent at a prime is the signed entry of the proposed row.
Measure the reduced rational product at the target precision. The
finite sum follows with one rounding unit independent of the number
of primes and of the exponent sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GRH.TerminalGainWeight (size column)
open PolynomialBisection (zle_congr zle_refl)
open Primes (prime)
open Products (fact)
open RationalFinitePart (prescribed subst_prescribed value_prescribed prescribed_tail)
open RationalPrimeValuation (value nonnegativeTail)
open RationalLogarithmRate (under)
open RationalSupMetric (numeratorOf denominatorOf)

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)}
  {s : Scale} {A : ZB} {N M L : PTm 1} {a H : ZT 1} {D : ZT 2}

def signedProduct (D : ZT 2) (N : PTm 1) := prescribed D N (var 0)

theorem signed_value (D : ZT 2) (hp : Δ ⊢[PRAAx] prime (var 0))
    (hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N)) :
    Δ ⊢[PRAAx] ZT.eq (value (var 0) (Syn.shift (signedProduct D N))) D := by
  have h := value_prescribed D (var 1) hp hi
  rw [show D.subst ![var 0,var 1] = D from congrArg₂ ZT.mk (inst2_vars _) (inst2_vars _)] at h
  rw [signedProduct,Syn.shift,subst_prescribed,Syn.subst_var]
  exact h

theorem signed_tail (D : ZT 2) (N : PTm 1) :
    Γ ⊢[PRAAx] nonnegativeTail (signedProduct D N) N := by
  unfold nonnegativeTail signedProduct
  ipra_enter [hp,hi] using [subst_prescribed]
  exact zle_congr rfl (ZT.toZ_eq (prescribed_tail D (var 1) hp hi)).symm (zle_refl _)

def productQuote (D : ZT 2) (N T c : PTm 1) (H : ZT 1) :=
  let q := signedProduct D N
  under (zabs (numeratorOf q)) (denominatorOf q) T (ZT.ofNat c*H-ZT.ofNat T)

theorem bound_of_product (hw : s.w = column M L) (hf : s.F = fact L)
    (ht : Γ ⊢[PRAAx] le one (s.U*s.F)) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*s.N) L) (mesh : Γ ⊢[PRAAx] le (size A s.N (var 0)) M)
    (real : Γ ⊢[PRAAx] zle a (ZT.ofNat zero))
    (actual : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s.N) ⟶ prime (var 0) ⟶
      zle (A.val (var 0) (var 1)) D))
    (test : Γ ⊢[PRAAx] productQuote D s.N (s.U*s.F) s.c H) :
    Γ ⊢[PRAAx] bound s a A H := by
  let V := {s with c := one}
  have loc : Γ ⊢[PRAAx] clears V A (signedProduct D s.N) := by
    unfold clears
    ipra_enter [hi,hp]
    have h := (actual.allOpen.wk.wk.impE hi).impE hp
    have e := signed_value (N := s.N) D hp hi
    ipra_zle [V,Syn.shift,one,PTm.subst_succ,PTm.subst_zero] zsl h with ZT.toZ_eq e
  have mass : Γ ⊢[PRAAx] le (size A s.N (var 0)) (one*M) :=
    le_congr (.eqRefl _) (one_mul M).eqSymm mesh
  have p : Γ ⊢[PRAAx] bound V (ZT.ofNat zero) A (ZT.ofNat s.c*H) :=
    integral_transfer_tail (s := V) hw hf ht hm hl test (signed_tail _ _) loc mass
      (by dsimp only [V]; ipra_zle 0)
  unfold bound at p ⊢
  simp only [total,V] at p ⊢
  ipra_zle zsl p + 𝔞 (s.U*s.F*s.c)*zsl real

#print axioms signed_value
#print axioms signed_tail
#print axioms bound_of_product

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
