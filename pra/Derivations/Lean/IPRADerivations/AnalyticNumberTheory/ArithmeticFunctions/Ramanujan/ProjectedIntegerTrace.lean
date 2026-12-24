import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedSquares
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RationalProjector
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceColumns

/-! # The constant coefficient of a projected integer vector

Convolution with the normalized Ramanujan projector weights the input
at index a by the Ramanujan sum at −a. Reflection removes the minus sign.
If the resulting signed trace is N times H, the constant coefficient
is the canonical integer code of H. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceColumns

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (cyclicTensor rationalProduct cyclic_product_represented)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors (modSub subst_modSub)
open RationalArithmetic (represents subst_represents)
open RationalIntegerNormalization (normalize_integer integerCode)
open RationalSignedInteger (represents_one)
open RationalSignedSquares (encode encode_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N a X : PTm n} {H : ZT n}

private theorem coefficient (Y : ZB) (a : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq ((rectangle Y).rows.val a (pairT (succ N) N))
      (Y.val a N * samples.val (modSub N zero a) N) := by
  rw [samples_at]
  ipra_zlc row_value (Γ := Γ) Y N a - ZT.toZ Γ (Y.val a N) * signed_modSub_zero hn a

theorem constant_of_trace (Y : ZB) (hn : Γ ⊢[PRAAx] le one N)
    (hx : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      represents (entry (Syn.shift X) (var 0)) (Y.val (var 0) (Syn.shift N)) (Syn.shift (one : PTm n))))
    (ht : Γ ⊢[PRAAx] ZT.eq ((rectangle Y).rows.sum N (pairT (succ N) N)) (ZT.ofNat N * H)) :
    Γ ⊢[PRAAx] entry (rationalProduct (cyclicTensor N) N X (rationalProjector N)) zero ≐
      integerCode H := by
  refine (cyclic_product_represented Y samples (rectangle Y).rows (x := N) (y := N)
    (z := pairT (succ N) N) (c := zero) (le_refl one) hn hn hx ?_ ?_).eqTrans
      (normalize_integer _ _ _ (Common.one_le_mul _ _ (le_refl one) hn) ?_)
  · ipra_enter [ha] using [subst_represents,subst_rationalProjector,ZB.subst_val]
    exact rationalProjector_represents _ _ ha
  · ipra_enter [_ha] with [hn] using [ZB.subst_val,ZT.subst_eq,ZT.subst_mul,subst_modSub]
    exact coefficient Y _ hn
  · ipra_zlc ht

def integers (Y : ZB) (N : PTm n) := sequence (encode Y) N N
ipra_subst integers [subst_sequence]

theorem integers_at (Y : ZB) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] entry (integers Y N) a ≐ integerCode (Y.val a N) := by
  rw [← encode_at]
  exact sequence_decode (encode Y) ha

theorem projected_constant (Y : ZB) (hn : Γ ⊢[PRAAx] le one N)
    (ht : Γ ⊢[PRAAx] ZT.eq ((rectangle Y).rows.sum N (pairT (succ N) N)) (ZT.ofNat N * H)) :
    Γ ⊢[PRAAx] entry (rationalProduct (cyclicTensor N) N (integers Y N) (rationalProjector N)) zero ≐
      integerCode H := by
  refine constant_of_trace Y hn ?_ ht
  ipra_enter [ha] using [subst_represents,subst_integers,ZB.subst_val]
  ipra_rw [integers_at Y ha] using [subst_represents,ZB.subst_val]
  exact represents_one _

#print axioms constant_of_trace
#print axioms integers_at
#print axioms projected_constant

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceColumns
