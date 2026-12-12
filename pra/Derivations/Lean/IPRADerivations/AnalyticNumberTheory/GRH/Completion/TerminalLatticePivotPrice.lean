import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivot

/-! Select a replacement of least signed determinant valuation
and compare it to every nonsingular column replacement. -/

set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalArithmetic (select select_one select_zero subst_select)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product subst_product)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open TerminalLocalReplacement (replace subst_replace)
open TerminalNewtonPrefix (subst_zle)
open TerminalIndexedCompanion (unit subst_unit)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalArgmin (selected selected_minimal subst_selected rationalLE_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def packed (p B D m : PTm n) := pairT (pairT p B) (pairT D m)
def score (p B D m u : PTm n) := normalize (order p (safe B D m u) m) one
def scoreBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  score (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def choice (p B D m : PTm n) := selected (PTm.toPR scoreBody) (m*m) (packed p B D m)
def best (p B D m : PTm n) := safe B D m (choice p B D m)

ipra_subst packed
ipra_subst score
ipra_subst choice [subst_selected]
ipra_subst best

theorem read_score (p B D m u : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.value (PTm.toPR scoreBody) u (packed p B D m) ≐ score p B D m u := by
  refine (toPR_eq (Γ := Γ) scoreBody ![u,packed p B D m]).eqTrans ?_
  change Γ ⊢[PRAAx] inst2 scoreBody u (packed p B D m) ≐ _
  ipra_eval [scoreBody,packed]

theorem minimum (p B D m u : PTm n) (hu : Γ ⊢[PRAAx] le u (m*m)) :
    Γ ⊢[PRAAx] zle (order p (best p B D m) m) (order p (safe B D m u) m) := by
  have t := rationalLE_congr (read_score p B D m _) (read_score p B D m u)
    (selected_minimal (PTm.toPR scoreBody) (m*m) u (packed p B D m) hu)
  have h := TerminalNewtonSecant.compare _ _ one one (le_refl _) (le_refl _) t
  unfold best choice
  ipra_zle zsl h

theorem minimum_at (p B D m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (replace B D m i j) m)) :
    Γ ⊢[PRAAx] zle (order p (best p B D m) m) (order p (replace B D m i j) m) := by
  have hu : Γ ⊢[PRAAx] le (m*i+j) (m*m) := le_of_lt (by ipra_le 𝔞 m*sl hi + sl hj)
  have e := address B D m i j hj
  ipra_rw [← e] at nz
  have t := minimum p B D m _ hu
  ipra_rw [(safe_at _ _ _ _ nz).eqTrans e] at t
  exact t

#print axioms read_score
#print axioms minimum
#print axioms minimum_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
