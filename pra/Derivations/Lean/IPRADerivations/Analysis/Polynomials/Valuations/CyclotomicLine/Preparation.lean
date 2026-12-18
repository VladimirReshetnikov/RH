import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicLine.Systems

/-!
# Preparing all the source evaluations

The uniform bound B on the sum of β values serves as a bound for
each individual line specialization. No initial points or bounds
on their evaluations are needed as separate inputs.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CyclotomicMultivariate (polynomial subst_polynomial original subst_original valid subst_valid
  sourceCost subst_sourceCost sourceCosts_at subst_source rows)
open CyclotomicTwists (targetSum subst_targetSum sources)
open PrimePowerGauss (denom subst_denom)
open RationalCyclotomicLattice (action subst_action)
open RationalMatrixHorner (input input_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D T s s₀ d E N G K C B k : PTm n}

theorem target_at (cap : Γ ⊢[PRAAx] valLE (targetSum T K) (valFin B one))
    (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] valLE (entry T k) (valFin B one) :=
  valLE_trans (valEq_of_eq (input_at T k)).andE₂ (valLE_trans (valSum_le_of_mem input T hk) cap)

theorem prepared_row (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hN : Γ ⊢[PRAAx] le two N)
    (hs : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C)
    (large : Γ ⊢[PRAAx] le (auxiliary p s₀ C B) H) (order : Γ ⊢[PRAAx] le (auxiliary p s₀ C B) G)
    (a : Γ ⊢[PRAAx] systems p U m H D T s s₀ d E N G K)
    (cap : Γ ⊢[PRAAx] valLE (targetSum T K) (valFin B one)) (hk : Γ ⊢[PRAAx] lt k K) :
    let Z := prepared p U m H D T s s₀ N K C B
    Γ ⊢[PRAAx] valid p U m H (polynomial Z k) (original Z k) s d E one (slopeDen p s₀ C B) ⋏
      valLE (sourceCost p U m H (polynomial Z k) (original Z k) s d)
        (valAdd (entry T k) (CyclotomicTwists.half C)) := by
  have e := prepared_at p U m H D T s s₀ N C B hk
  have z := systems_at a hk
  have y := z.andE₂.andE₂
  have t := source_bound hp u dim hN hs hC y.andE₁ (target_at cap hk) large order
    y.andE₂.andE₁ z.andE₂.andE₁ y.andE₂.andE₂
  dsimp only
  ipra_rw [e.andE₁,e.andE₂] using [subst_valid,subst_valLE,subst_sourceCost]
  exact .andI (.andI z.andE₁ (.andI z.andE₂.andE₁ t.andE₁)) t.andE₂

theorem prepare (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hN : Γ ⊢[PRAAx] le two N)
    (hs : Γ ⊢[PRAAx] le one s₀) (hC : Γ ⊢[PRAAx] le one C)
    (large : Γ ⊢[PRAAx] le (auxiliary p s₀ C B) H) (order : Γ ⊢[PRAAx] le (auxiliary p s₀ C B) G)
    (a : Γ ⊢[PRAAx] systems p U m H D T s s₀ d E N G K)
    (cap : Γ ⊢[PRAAx] valLE (targetSum T K) (valFin B one)) :
    let Z := prepared p U m H D T s s₀ N K C B
    Γ ⊢[PRAAx] rows p U m H Z s d E K one (slopeDen p s₀ C B) ⋏ sources p U m H Z s d K T C := by
  refine .andI ?_ ?_
  · unfold rows
    ipra_enter [hk] with [hp,u,dim,hN,hs,hC,large,order,a,cap] using [subst_prime,subst_action,
      subst_denom,subst_auxiliary,subst_systems,subst_valLE,subst_targetSum,subst_valFin,subst_valid,
      subst_polynomial,subst_original,subst_prepared,subst_slopeDen]
    exact (prepared_row hp u dim hN hs hC large order a cap hk).andE₁
  · unfold sources valUniformError
    ipra_enter [hk] with [hp,u,dim,hN,hs,hC,large,order,a,cap] using [subst_prime,subst_action,
      subst_denom,subst_auxiliary,subst_systems,subst_valLE,subst_targetSum,subst_valFin,subst_inst2,
      subst_source,subst_prepared,subst_valAdd,CyclotomicTwists.subst_half]
    ipra_rw [sourceCosts_at,input_at] using [subst_valLE,subst_valAdd]
    exact (prepared_row hp u dim hN hs hC large order a cap hk).andE₂

#print axioms target_at
#print axioms prepared_row
#print axioms prepare

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine
