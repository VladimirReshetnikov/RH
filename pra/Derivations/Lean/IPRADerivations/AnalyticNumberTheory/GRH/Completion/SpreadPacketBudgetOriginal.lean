import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetScale

/-! Transport both scalar tests to finite sums over the original packet addresses. At zero the diagonal target is the squared accuracy. At every other group element the target is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open SpreadPacketAction (block byClass)
open TerminalLatticeSample (packetProgram)
open SpreadGramError (sub_congr)
open SpreadPacketProjection (small rawCost allowance)
open SpreadRamifiedBudget (accuracy)
open SpreadProjectedOrbit (sixth)
open TerminalContext (Consistent Uses close)

variable {n : ℕ} {Ω : Set (Fm PTm n)}

def centered (P : PTm 3) (r : PTm 2) (θ : PTm 1) (K M y b i j : PTm n) :=
  qsub (qmul (naturalPoint (accuracy b*accuracy b)) (delta i j)) (pairing P r θ K M y zero i j)

theorem original_zero (P : PTm 3) (r : PTm 2) (θ : PTm 1) (K M d y b i j : PTm n)
    (max : Maximal Consistent Ω) (key : (block θ y ≐ K) ∈ Ω)
    (hb : le one b ∈ Ω) (hd : le one d ∈ Ω)
    (hi : lt i d ∈ Ω) (hj : lt j d ∈ Ω)
    (e : small (tolerance b d) (centered P r θ K M y b i j) ∈ Ω) :
    small (rawCost (accuracy b*accuracy b)
      (allowance ((sixth b*sixth b)*((one+zero)*(d*d))) (one*d)))
        (error (packetProgram (byClass P r) θ) M d y (accuracy b*accuracy b) i j) ∈ Ω := by
  let Δ := [block θ y ≐ K,le one b,le one d,lt i d,lt j d,
    small (tolerance b d) (centered P r θ K M y b i j)]
  have get (z : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get z := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,key,hb,hd,hi,hj,e])
    (replace_bound (tolerance_eq b d (get 1) (get 2))
      (sub_congr (.eqRefl _) (pairing_eq P r θ K M d y zero i j (get 0) (get 3) (get 4))) (get 5))

theorem original_cross (P : PTm 3) (r : PTm 2) (θ : PTm 1) (K M d y g i j a : PTm n)
    (max : Maximal Consistent Ω) (key : (block θ y ≐ K) ∈ Ω)
    (hi : lt i d ∈ Ω) (hj : lt j d ∈ Ω)
    (e : small a (pairing P r θ K M y g i j) ∈ Ω) :
    small a (crossEntry (packetProgram (byClass P r) θ) M d y g i j) ∈ Ω := by
  let Δ := [block θ y ≐ K,lt i d,lt j d,small a (pairing P r θ K M y g i j)]
  have get (z : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get z := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,key,hi,hj,e])
    (replace_bound (.eqRefl _) (pairing_eq P r θ K M d y g i j (get 0) (get 1) (get 2)) (get 3))

#print axioms original_zero
#print axioms original_cross

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
