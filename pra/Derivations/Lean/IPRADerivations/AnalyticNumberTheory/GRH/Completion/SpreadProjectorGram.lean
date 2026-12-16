import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadSignedCauchy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramCovariance

/-! The projection estimate in fixed coordinates. Pair a cleared
projector with the row Gram matrix of the translated columns.
Its squared Frobenius norm bound replaces a change to an adapted
orthonormal basis. Integer division is performed once after summing. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorGram

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open SpreadGramEntries (Coordinates channel)
open SpreadGramExchange (mass exchange)
open LeanProofs.IPRA.Analysis.SpreadRamifiedDifference (energy subst_energy)
open LeanProofs.IPRA.Analysis.SpreadSignedCauchy (dot complex)
open SpreadGramCovariance (covariance mass_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The real and imaginary parts of D·P[i,k] are stored at k·L+i. -/
structure Projector where
  re : ZB
  im : ZB

def parameter (L N x : PTm n) := pairT N (pairT L x)

def size (P : Projector) (L N x : PTm n) :=
  energy P.re (L*L) (parameter L N x) + energy P.im (L*L) (parameter L N x)

def realFrobenius (P : Projector) (X : Coordinates) (L N x : PTm n) :=
  dot P.re P.im (channel X false false).rows (channel X false true).rows (L*L) (parameter L N x)

def amount (P : Projector) (X : Coordinates) (L N x D : PTm n) :=
  quo (zabs (realFrobenius P X L N x)) D

ipra_subst parameter
ipra_subst size

theorem pairing (P : Projector) (X : Coordinates) (L N x : PTm n)
    (hL : Γ ⊢[PRAAx] L ≐ succ (pred L)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    let t := zabs (realFrobenius P X L N x)
    Γ ⊢[PRAAx] le (t*t) (size P L N x*mass X true N L x) := by
  intro t
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (exchange X L N x hL hN))
    (complex P.re P.im (channel X false false).rows (channel X false true).rows (L*L) (parameter L N x))

theorem divide (t D B : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le (t*t) (D*D*B)) :
    Γ ⊢[PRAAx] le (quo t D*quo t D) B := by
  have m := Division.mul_quo_le (x := t) (Common.pos_of_one_le hd)
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hd hd)
  exact le_congr (by ipra_ring) (.eqRefl _) (le_trans (Common.mul_le_mul m m) h)

theorem upper (P : Projector) (X : Coordinates) (B p inv : PTm 2) (r G d L x y V D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hL : Γ ⊢[PRAAx] L ≐ succ (pred L))
    (hN : Γ ⊢[PRAAx] G*d ≐ succ (pred (G*d)))
    (proj : Γ ⊢[PRAAx] le (size P L (G*d) x) (D*D*r))
    (ref : Γ ⊢[PRAAx] le (ap2 (sumF B) (d*(G*d)) y) V)
    (cells : Γ ⊢[PRAAx] covariance X B p inv G d L x y) :
    let t := amount P X L (G*d) x D
    Γ ⊢[PRAAx] le (t*t) (r*G*V) := by
  intro t
  apply divide _ _ _ hD
  have gram := mass_bound X B p inv _ _ _ _ _ _ ref cells
  exact le_trans (pairing P X L _ x hL hN)
    (le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul proj gram))

#print axioms upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorGram
