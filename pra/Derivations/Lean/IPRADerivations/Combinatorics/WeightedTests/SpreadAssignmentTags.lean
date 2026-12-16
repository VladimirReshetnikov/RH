import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentChild
import IPRADerivations.Combinatorics.WeightedTests.SpreadAxisBound
import IPRADerivations.Core.OrderTactics

/-! # Separate nonzero vector and dual labels in one digit

At width at most ρ, pad the vector index by zeros to width ρ.
With M = q^ρ, use 1 through M−1 for vectors and M through
2M−2 for dual vectors. Both zero inputs have the vacant label. -/

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueAxes (query subst_query)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit (stabilizes subst_stabilizes)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M j z t k a b : PTm n}

def radix (M : PTm n) := pred M + M
def dualIndex (M b : PTm n) := sg b * (pred M + b)
def atPlace (j M z t : PTm n) := pairT j (pairT M (pairT z t))
def request (a b k j M z t : PTm n) := query a b (pairT k (atPlace j M z t))

ipra_subst radix
ipra_subst dualIndex [sg]
ipra_subst atPlace
ipra_subst request

def payload (r : PTm n) := sndT (sndT (sndT r))
ipra_subst payload

def primal : PTm 2 := fstT (var 1)
def dual : PTm 2 :=
  dualIndex (fstT (sndT (payload (var 1)))) (fstT (sndT (var 1)))

def orbit (V A : PTm 2) : PTm 2 :=
  let p := payload (var 1)
  action V (var 0) (fstT p) (inst2 A zero (var 1)) (fstT (sndT (sndT p)))

theorem primal_at (a b k j M z t : PTm n) :
    Γ ⊢[PRAAx] inst2 primal zero (request a b k j M z t) ≐ a := by
  ipra_eval [primal,request,query]

theorem payload_at (a b k j M z t : PTm n) :
    Γ ⊢[PRAAx] payload (request a b k j M z t) ≐ atPlace j M z t := by
  unfold payload request query
  exact (snd_pair a (pairT b (pairT k (atPlace j M z t)))).sndE.sndE

theorem dual_at (a b k j M z t : PTm n) :
    Γ ⊢[PRAAx] inst2 dual zero (request a b k j M z t) ≐ dualIndex M b := by
  ipra_eval [dual,payload,request,query,atPlace,subst_dualIndex]
  ipra_rw [payload_at a b k j M z t] using [subst_dualIndex]
  unfold atPlace
  ipra_rw [snd_pair j _,fst_pair M _] using [subst_dualIndex]

theorem orbit_at (V A : PTm 2) (s a b k j M z t : PTm n) :
    Γ ⊢[PRAAx] inst2 (orbit V A) s (request a b k j M z t) ≐
      action V s j (inst2 A zero (request a b k j M z t)) z := by
  change Γ ⊢[PRAAx] Syn.subst ![s,request a b k j M z t] (orbit V A) ≐ _
  simp only [orbit,subst_action,subst_fstT,subst_sndT,subst_payload,subst_inst2,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [payload_at a b k j M z t] using [subst_action]
  unfold atPlace
  ipra_rw [fst_pair j _,snd_pair j _,snd_pair M _,fst_pair z _] using [subst_action]

theorem represented_orbit (V A : PTm 2) (G a b k j M z t : PTm n) :
    let r := request a b k j M z t
    Γ ⊢[PRAAx] represented (orbit V A) V G j (inst2 A zero r) z r := by
  intro r
  unfold represented
  ipra_enter [_hs,h] using [subst_action,subst_stabilizes,subst_inst2,r,subst_request]
  exact (orbit_at V A _ _ _ _ _ _ _ _).eqSymm.eqTrans
    ((Common.eq_of_eqb h).eqTrans (orbit_at V A _ _ _ _ _ _ _ _))

theorem primal_records (V : PTm 2) (G b k j z t : PTm n)
    (ha : Γ ⊢[PRAAx] lt a M) (nz : Γ ⊢[PRAAx] neg (zero ≐ a)) :
    Γ ⊢[PRAAx] records V primal (orbit V primal) G (radix M) j z (request a b k j M z t) := by
  have h : Γ ⊢[PRAAx] le one a := OrderTactics.one_le_of_ne_zero (.impI (nz.wk.impE Prf.hyp0.eqSymm))
  have e := primal_at (Γ := Γ) a b k j M z t
  exact .andI (le_congr (.eqRefl _) e.eqSymm h)
    (.andI (lt_congr e.eqSymm (.eqRefl _) (lt_of_lt_of_le ha (le_add_left _ _)))
      (represented_orbit _ _ _ _ _ _ _ _ _ _))

theorem dual_records (V : PTm 2) (G a k j z t : PTm n)
    (hb : Γ ⊢[PRAAx] lt b M) (nz : Γ ⊢[PRAAx] neg (zero ≐ b)) :
    Γ ⊢[PRAAx] records V dual (orbit V dual) G (radix M) j z (request a b k j M z t) := by
  have h : Γ ⊢[PRAAx] le one b := OrderTactics.one_le_of_ne_zero (.impI (nz.wk.impE Prf.hyp0.eqSymm))
  refine .andI ?_ (.andI ?_ (represented_orbit _ _ _ _ _ _ _ _ _ _))
  · ipra_rw [dual_at a b k j M z t]
    unfold dualIndex
    ipra_rw [Common.sg_of_one_le h,one_mul]
    exact le_trans h (le_add_left _ _)
  · ipra_rw [dual_at a b k j M z t]
    unfold dualIndex radix
    ipra_rw [Common.sg_of_one_le h,one_mul]
    exact le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hb)

#print axioms primal_records
#print axioms dual_records

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
