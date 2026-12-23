import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitActionInvariance
import IPRADerivations.Foundations.ApproximateWitness
import IPRADerivations.Core.EvalTactics

/-! # Choosing a site in the orbit of a modular unit

At site t use the score t + φ(D) f(t). This orders sites by f
and breaks ties by the site itself. The remainder of the minimum
is the selected site, even if several powers attain the minimum. -/

set_option autoImplicit false
set_option maxHeartbeats 990000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ApproximateWitness (argmin argmin_spec)
open LeanProofs.IPRA.Probability.FiniteLaws (Mn mn_le)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def site (D a s j : PTm n) := entry (unitAction D (pw a j)) s
ipra_subst site [subst_entry,subst_unitAction,pw,subst_ap2]

theorem site_lt {D a s : PTm n} (j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (cop : Γ ⊢[PRAAx] gcd a D ≐ one) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] lt (site D a s j) (phi D) :=
  (unit_action_of_coprime hD (coprime_pow_left cop j) hs).andE₁

def cost (f : PTm 2) (D x t : PTm n) := t + phi D * inst2 f t x
ipra_subst cost [phi,subst_ap2,subst_inst2]

def args (D a x s : PTm n) := pairT (pairT D a) (pairT x s)
ipra_subst args

def score (f : PTm 2) : PTm 2 :=
  let l := fstT (var 1)
  let r := sndT (var 1)
  cost f (fstT l) (fstT r) (site (fstT l) (sndT l) (sndT r) (var 0))

theorem score_at (f : PTm 2) (D a x s j : PTm n) :
    Γ ⊢[PRAAx] inst2 (score f) j (args D a x s) ≐ cost f D x (site D a s j) := by
  ipra_eval [score,args,subst_cost,subst_site]

def best (f : PTm 2) (D a x s : PTm n) := Mn (score f) (phi D) (args D a x s)
def index (f : PTm 2) (D a x s : PTm n) := argmin (score f) (phi D) (args D a x s)
def rep (f : PTm 2) (D a x s : PTm n) := rem (best f D a x s) (phi D)
ipra_subst best [Mn,subst_ap2,phi,subst_args]
ipra_subst rep [subst_best,rem,phi,subst_ap2]

theorem best_le (f : PTm 2) (D a x s i : PTm n) (hi : Γ ⊢[PRAAx] le i (phi D)) :
    Γ ⊢[PRAAx] le (best f D a x s) (cost f D x (site D a s i)) :=
  le_congr (.eqRefl _) (score_at _ _ _ _ _ _) (mn_le _ hi)

theorem rep_spec (f : PTm 2) (x : PTm n) {D a s : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let j := index f D a x s
    let t := rep f D a x s
    Γ ⊢[PRAAx] le j (phi D) ⋏ t ≐ site D a s j ⋏ lt t (phi D) ⋏
      cost f D x t ≐ best f D a x s := by
  intro j t
  have w := argmin_spec (Γ := Γ) (score f) (phi D) (args D a x s)
  have bound := site_lt j hD cop hs
  have win := (score_at f D a x s j).eqSymm.eqTrans w.andE₂
  have read : Γ ⊢[PRAAx] t ≐ site D a s j :=
    (rem_of_eq win.eqSymm).eqTrans ((Division.rem_add_mul _ _ _).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le (Order.phi_positive hD)) bound).andE₂)
  refine .andI w.andE₁ (.andI read (.andI (lt_congr read.eqSymm (.eqRefl _) bound) ?_))
  exact (congrAdd read (congrMul (.eqRefl _) (congrInst2 f read (.eqRefl _)))).eqTrans win

#print axioms site_lt
#print axioms score_at
#print axioms best_le
#print axioms rep_spec

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit
