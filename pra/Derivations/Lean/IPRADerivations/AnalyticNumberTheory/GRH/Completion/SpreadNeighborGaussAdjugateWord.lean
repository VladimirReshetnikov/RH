import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussAuxiliary

/-! Pack a scaled row of the adjugate into a single residue word,
using the Bézout inverse of the determinant. The caller can choose
the additional multiplier independently of the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SpreadNeighborAdjugate (adjugate subst_adjugate)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit subst_packed)
open SpreadNeighborNormalize (inverse subst_inverse)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

def multiplier (M d q a : PTm n) := a * inverse (disc M d q) q

def data (M d q a i : PTm n) := pairT (pairT M d) (pairT q (pairT a i))

def digits : PTm 2 :=
  let m := fstT (var 1)
  let q := fstT (sndT (var 1))
  let t := sndT (sndT (var 1))
  rem (multiplier (fstT m) (sndT m) q (fstT t) *
    residue (cell (adjugate (fstT m) (sndT m)) (sndT t) (var 0)) q) q

def word (M d q a i : PTm n) := packed digits d (data M d q a i) q

ipra_subst multiplier [subst_inverse,subst_disc]
ipra_subst data
ipra_subst word [subst_data,subst_packed]

theorem digits_at (M d q a i k : PTm n) :
    Γ ⊢[PRAAx] inst2 digits k (data M d q a i) ≐
      rem (multiplier M d q a * residue (cell (adjugate M d) i k) q) q := by
  ipra_eval [digits,data,subst_multiplier,subst_residue,subst_cell,subst_adjugate]

theorem valid (M d q a i : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      lt (inst2 digits (var 0) (Syn.shift (data M d q a i))) (Syn.shift q)) := by
  ipra_enter [_hk] with [hq] using [subst_data]
  ipra_rw [digits_at]
  exact (div_mod_at (Common.pos_of_two_le hq)).andE₂

theorem bounded (M d q a i : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] lt (word M d q a i) (pw q d) :=
  packed_lt _ _ _ _ (valid _ _ _ _ _ hq)

theorem read (M d q a i k : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] digit q (word M d q a i) k ≐
      rem (multiplier M d q a * residue (cell (adjugate M d) i k) q) q :=
  (packed_digit _ _ _ _ _ (valid _ _ _ _ _ hq) hk).eqTrans (digits_at _ _ _ _ _ _)

theorem pay {M d q i j : PTm n} (a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (g : Γ ⊢[PRAAx] integral M d) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (u : Γ ⊢[PRAAx] gcd (disc M d q) q ≐ one) :
    Γ ⊢[PRAAx] rem (multiplier M d q a*dot M d q i j) q ≐ rem (a*eqb i j) q := by
  refine (rem_mul_congr (Common.pos_of_two_le hq) (.eqRefl _)
    (adjugate_mod (le_trans Common.one_le_two hq) g hi hj)).eqTrans ?_
  unfold multiplier inverse
  exact (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans
    (PowerResidue.mul_inv_rem hq u _)

end Cofactor

#print axioms Cofactor.pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
