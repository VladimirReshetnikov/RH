import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussTranspose

/-! Contract the actual polar form against a probe v, leaving the
input digit free. The resulting row includes all f trace coefficients
weighted by the digits of the channel b. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadNeighborSquareShell (trace subst_trace)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def component (T : PTm 2) (q d b v x ℓ i : PTm n) :=
  digit q b ℓ * both (trace T ℓ x) q d v i

def fieldBody (T : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  component T (fstT a) (sndT a) (fstT b) (sndT c) (sndT b) (var 0) (fstT c)

def field (T : PTm 2) (q d f b v x i : PTm n) :=
  ap2 (sumF (fieldBody T)) f (bundle q d b i v x)

def weighted (T : PTm 2) : PTm 3 :=
  let a := fstT (var 2)
  let b := fstT (sndT (var 2))
  let c := sndT (sndT (var 2))
  digit (fstT a) (fstT c) (var 1) *
    component T (fstT a) (sndT a) (fstT b) (sndT c) (sndT b) (var 0) (var 1)

ipra_subst component [subst_digit,subst_trace,subst_both]
ipra_subst field [subst_bundle]

theorem field_at (T : PTm 2) (q d b i v x ℓ : PTm n) :
    Γ ⊢[PRAAx] inst2 (fieldBody T) ℓ (bundle q d b i v x) ≐ component T q d b v x ℓ i := by
  ipra_eval [fieldBody,bundle,subst_component]

theorem weighted_at (T : PTm 2) (q d b h v x ℓ i : PTm n) :
    Γ ⊢[PRAAx] inst3 (weighted T) ℓ i (bundle q d b h v x) ≐
      digit q h i*component T q d b v x ℓ i := by
  ipra_eval [weighted,bundle,subst_component,subst_digit]

theorem probe_at (T : PTm 2) (q d f b h v x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (weighted T)) i (pairT f (bundle q d b h v x)) ≐
      digit q h i*field T q d f b v x i := by
  refine (pB_at _ _ _ _).eqTrans ?_
  apply sum_scale_bounded
  ipra_enter [_hℓ] using [subst_bundle,subst_digit]
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair,weighted_at,field_at]

def bothBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  digit (fstT b) (fstT (sndT b)) (var 0)*
    both (fstT a) (fstT b) (sndT a) (sndT (sndT b)) (var 0)

theorem both_at (A q d h v i : PTm n) :
    Γ ⊢[PRAAx] inst2 bothBody i (pairData A q d h v) ≐ digit q h i*both A q d v i := by
  ipra_eval [bothBody,pairData,subst_digit,subst_both]

theorem together (A q d h v : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF bothBody) d (pairData A q d h v) ≐
      pairing A q d h v + pairing A q d v h := by
  refine Prf.eqTrans ?_ (congrAdd (.eqRefl _) (swap _ _ _ _ _).eqSymm)
  apply sum_parts
  ipra_enter [_hi] using [subst_pairData]
  ipra_rw [both_at,product_body_at,by_column]
  unfold both
  ipra_ring

theorem matrix_at (T : PTm 2) (q d b h v x ℓ : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (weighted T)) ℓ (pairT d (bundle q d b h v x)) ≐
      inst2 (traceBody T) ℓ (bundle q d b h v x) + inst2 (traceBody T) ℓ (bundle q d b v h x) := by
  ipra_rw [trace_at T q d b h v,trace_at T q d b v h] using [subst_pairing,subst_digit,subst_trace]
  refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans ?_
    ((congrMul (.eqRefl (digit q b ℓ)) (together (trace T ℓ x) q d h v)).eqTrans (by ipra_ring)))
  apply sum_scale_bounded
  ipra_enter [_hi] using [subst_bundle,subst_digit,subst_pairData,subst_trace]
  rw [inst2_rowB]
  ipra_rw [fst_pair,snd_pair,weighted_at,both_at]
  unfold component
  ipra_ring

theorem contraction (T : PTm 2) (q d f b h v x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (pB (weighted T))) d (pairT f (bundle q d b h v x)) ≐
      polar T q d f b h v x := by
  refine (fubini _ _ _ _).eqSymm.eqTrans ?_
  apply sum_parts
  ipra_enter [_hℓ] using [subst_bundle]
  exact matrix_at _ _ _ _ _ _ _ _

#print axioms contraction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
