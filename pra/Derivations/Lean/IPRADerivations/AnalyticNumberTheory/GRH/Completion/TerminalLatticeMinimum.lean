import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonSecant

/-! Minimize the actual signed determinant valuation among all orbit
submatrices. A singular candidate is sent to the initial columns,
so no prior bounds on numerator or denominator valuations enter. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Signum (sg)
open RationalArgmin (rationalLE_congr selected selected_minimal subst_selected)
open RationalArithmetic (select select_one select_zero)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def volume (X B m u : PTm n) := determinant (pool X B m u) m
def safe (X B m u : PTm n) :=
  select (sg (zabs (numeratorOf (volume X B m u)))) (initial m) u
def price (p X B m u : PTm n) := normalize (value p (volume X B m u)) one
def score (p X B m u : PTm n) := price p X B m (safe X B m u)

def input (p X B m : PTm n) := pairT (pairT p X) (pairT B m)
def scoreBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  score (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def index (p X B m : PTm n) :=
  safe X B m (selected (PTm.toPR scoreBody) (limit m) (input p X B m))

def basis (p X B m : PTm n) := pool X B m (index p X B m)

ipra_subst volume [subst_determinant,subst_pool]
ipra_subst safe [RationalArithmetic.subst_select,sg,subst_zabs,subst_numeratorOf,subst_volume,subst_initial]
ipra_subst price [subst_normalize,subst_value,subst_volume]
ipra_subst score [subst_price,subst_safe]
ipra_subst input
ipra_subst index [subst_safe,subst_selected,subst_input,subst_limit]
ipra_subst basis [subst_pool,subst_index]

theorem safe_at (X B m u : PTm n) (h : Γ ⊢[PRAAx] nonzero (volume X B m u)) :
    Γ ⊢[PRAAx] safe X B m u ≐ u :=
  select_one _ _ _ (Common.sg_of_one_le h)

theorem valid (X B m u : PTm n) (h : Γ ⊢[PRAAx] nonzero (volume X B m (initial m))) :
    Γ ⊢[PRAAx] nonzero (volume X B m (safe X B m u)) := by
  ipra_cases (lt_or_le zero (zabs (numeratorOf (volume X B m u)))) as [nz,z] with [h]
  · ipra_rw [safe_at X B m u nz] using [subst_nonzero,subst_volume]
    exact nz
  · have hz := le_antisymm z (zero_le _)
    have e : _ ⊢[PRAAx] safe X B m u ≐ initial m :=
      select_zero _ _ _ ((Common.congrSg hz).eqTrans Signum.sg_zero)
    ipra_rw [e] using [subst_nonzero,subst_volume]
    exact h

theorem score_at (p X B m u : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.value (PTm.toPR scoreBody) u (input p X B m) ≐ score p X B m u := by
  refine (toPR_eq (Γ := Γ) scoreBody ![u,input p X B m]).eqTrans ?_
  change Γ ⊢[PRAAx] inst2 scoreBody u (input p X B m) ≐ _
  ipra_eval [scoreBody,input]

theorem minimal (p X B m u : PTm n) (hu : Γ ⊢[PRAAx] le u (limit m))
    (hn : Γ ⊢[PRAAx] nonzero (volume X B m u)) :
    Γ ⊢[PRAAx] zle (value p (determinant (basis p X B m) m)) (value p (volume X B m u)) := by
  have t := rationalLE_congr (score_at p X B m _) (score_at p X B m u)
    (selected_minimal (PTm.toPR scoreBody) (limit m) u (input p X B m) hu)
  unfold score at t
  ipra_rw [safe_at X B m u hn] at t using [subst_price,RationalArgmin.subst_rationalLE]
  have a := TerminalNewtonSecant.compare _ _ one one (le_refl _) (le_refl _) t
  unfold basis index volume
  unfold volume at a
  ipra_zle zsl a

#print axioms valid
#print axioms minimal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
