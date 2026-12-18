import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeHeight
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.SignedUniform
import IPRADerivations.Foundations.SignedWeightedColumns

/-! # Products of an object-level family of signed heights

Read one row for each factor. A bound for each factor at the common
scale gives one bound on their product. The prime table is collected
by columns, before the finite sum is rounded. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis.SignedUniform (rectangle)
open LeanProofs.IPRA.Foundations.SignedWeightedColumns (matrix transpose)
open GRH.TerminalEmbeddingSource (fees)
open GRH.TerminalGainPrice (at_variable)
open GRH.TerminalDeterminantProduct (primeMajorant)
open GRH.TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)}

def factors (s : Scale) (m : PTm 1) (a R : ZB) (u : PTm 2) (H : ZT 1) :=
  let shift := fun i : Fin 1 => (var i.succ : PTm 2)
  Fm.all (lt (var 0) (Syn.shift m) ⟶ zle
    (ZT.ofNat (Syn.shift (s.U*s.F*s.c))*a.val (var 0) (var 1)+
      ZT.ofNat (Syn.shift (s.K*s.U))*(matrix R u s.w).rowBody.sum (Syn.shift s.N)
        (pairT (var 0) (var 1)))
    ((ZT.ofNat (s.K*s.c)*H).subst shift))

theorem family (s : Scale) (m : PTm 1) (a R : ZB) (u : PTm 2) (H : ZT 1)
    (h : Γ ⊢[PRAAx] factors s m a R u H) :
    Γ ⊢[PRAAx] bound s (a.sum m (var 0)) (fees R u m) (ZT.ofNat m*H) := by
  have rows := rectangle a (matrix R u s.w) (s.U*s.F*s.c) (s.K*s.U) m s.N (var 0) (var 0)
    (ZT.ofNat (s.K*s.c)*H) h
  have eq := transpose (Γ := Γ) R u s.w m s.N (var 0 : PTm 1)
  rw [at_variable] at eq
  unfold bound total
  ipra_zle zsl rows with 𝔞 (s.K*s.U)*ZT.toZ_eq eq

theorem with_scalar {s : Scale} {m M L : PTm 1} (v : PTm 1) {a R B A : ZB} {u : PTm 2}
    {H J b d : ZT 1} (hw : s.w = column M L)
    (scalar : Γ ⊢[PRAAx] bound s b B J) (rows : Γ ⊢[PRAAx] factors s m a R u H)
    (arch : Γ ⊢[PRAAx] zle d (a.sum m (var 0)+ZT.ofNat v*b))
    (finite : Γ ⊢[PRAAx] primeMajorant A (combine (fees R u m) B v) s.N) :
    Γ ⊢[PRAAx] bound s d A (ZT.ofNat m*H+ZT.ofNat v*J) := by
  have h := product v (family _ _ _ _ _ _ rows) scalar
  exact of_primes hw h arch finite (by ipra_zle 0)

#print axioms family
#print axioms with_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
