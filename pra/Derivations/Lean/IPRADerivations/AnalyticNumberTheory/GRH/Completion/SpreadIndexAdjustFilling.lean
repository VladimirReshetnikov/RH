import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PairedValuations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPrimaryRange

/-! # A common adjustment of the two primary costs

Both costs depend additively on the clearing exponent of the filling.
Use one scalar, with the larger positive deficit at each prime in
the finite range. Changing the filling leaves the coefficient lists
and all four primary address matrices unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open Primes (prime)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixValuation (optimalScale_scaled)
open RationalPrimeValuation (nonzero value pairedScale pairedScale_shift)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 2)} (a : Data 1) (L r : PTm 1)
variable (z j : ZT 2) (d : PTm 2) (N : PTm 1)

def adjustment :=
  pairedScale (leftCost a L r (var 0) (var 1) j - z) (rightCost a L r (var 0) (var 1) j d - z)
    (var 0) N

def adjusted : Data 1 :=
  { a with filling := scaleMat (adjustment a L r z j d N) a.filling a.rows a.coordinates }

private theorem lower (v : PacketExponents 2) (b : ZT 2) {f t s : ZT 2}
    (hs : Γ ⊢[PRAAx] ZT.eq s (f-t))
    (h : Γ ⊢[PRAAx] zle (v.projected f b - z) t) :
    Γ ⊢[PRAAx] zle (v.projected s b) z := by
  unfold PacketExponents.projected at h ⊢
  ipra_zle zsl h with -ZT.toZ_eq hs

private theorem deficits (a b : ZT 2) {p : Fm PTm 2}
    (h : Γ ⊢[PRAAx] p ⟶ zle a z ⋏ zle b z) :
    Γ ⊢[PRAAx] p ⟶ zle (a-z) (ZT.ofNat zero) ⋏ zle (b-z) (ZT.ofNat zero) := by
  refine .impI ?_
  have h' := h.wk.impE Prf.hyp0
  exact .andI (by ipra_zle zsl h'.andE₁) (by ipra_zle zsl h'.andE₂)

theorem adjusted_primary {i k : PTm 2}
    (hp : Γ ⊢[PRAAx] prime (var 0))
    (hi : Γ ⊢[PRAAx] lt i (Syn.shift a.rows))
    (hk : Γ ⊢[PRAAx] lt k (Syn.shift a.coordinates))
    (hn : Γ ⊢[PRAAx] nonzero (cell (Syn.shift a.filling) i k))
    (out : Γ ⊢[PRAAx] le (Syn.shift N) (var 0) ⟶ primaryTests a L r (var 0) (var 1) z j d) :
    Γ ⊢[PRAAx] primaryTests (adjusted a L r z j d N) L r (var 0) (var 1) z j d := by
  let u := packets a L r (var 0 : PTm 2) (var 1)
  let f := value (var 0) (filling a (var 0 : PTm 2) (var 1))
  let c := adjustment a L r z j d N
  have cost : Γ ⊢[PRAAx] nonzero (Syn.shift c) ⋏
      zle (u.left.projected f j - z) (value (var 0) (Syn.shift c)) ⋏
      zle (u.right.projected f (j + ZT.ofNat d) - z) (value (var 0) (Syn.shift c)) := by
    exact pairedScale_shift _ _ N hp
      (deficits z (leftCost a L r (var 0) (var 1) j) (rightCost a L r (var 0) (var 1) j d) out)
  have he : Γ ⊢[PRAAx] ZT.eq
      (value (var 0) (filling (adjusted a L r z j d N) (var 0 : PTm 2) (var 1)))
      (f - value (var 0) (Syn.shift c)) := by
    have read (v : PTm 1) : SignedGammaWindowSelection.Grid.scalarAt v (var 1 : PTm 2) = Syn.shift v :=
      TerminalWeightedWitness.read v
    simp only [f, filling, adjusted, read, Syn.shift, subst_scaleMat]
    exact optimalScale_scaled hp cost.andE₁ hi hk hn
  exact .andI (lower z u.left j he cost.andE₂.andE₁)
    (lower z u.right (j + ZT.ofNat d) he cost.andE₂.andE₂)

#print axioms adjusted_primary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents
