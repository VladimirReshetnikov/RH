import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionAllowance

/-! A scalar test per omitted slot suffices for the exact energy test. The code for the table may depend on the entire input, and the comparisons can be checked separately at term indices. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianPositiveRealArithmetic (positive)
open TerminalContext (Consistent Uses close)

variable {n : ℕ} {Ω : Set (Fm PTm n)}

def entryTests (Z D K C d a : PTm n) (Ω : Set (Fm PTm n)) :=
  ∀ c j t : PTm n, lt c C ∈ Ω → lt j (monus K D) ∈ Ω → lt t d ∈ Ω →
    small a (cell Z (K*c+(D+j)) t) ∈ Ω

theorem entries_cost (Z D K C d a : PTm n) (max : Maximal Consistent Ω)
    (h : le D K ∈ Ω) (e : entryTests Z D K C d a Ω) :
    positive (qsub (qmul (naturalPoint C)
      (qmul (naturalPoint (monus K D)) (qmul (naturalPoint d) a))) (tailEnergy Z D K C d)) ∈ Ω := by
  refine omitted_rows _ _ _ _ _ _ max ?_
  intro c j hc hj
  let Δ := [le D K,lt c C,lt j (monus K D)]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  have b := close max (Γ := Δ) (by simp [Δ,Uses,h,hc,hj])
    (slot_bound D K C c j (get 0) (get 1) (get 2))
  exact row_cost _ _ _ _ _ max b (fun t ht => e c j t hc hj ht)

theorem tail_of_entries (Z D K C d w : PTm n) (max : Maximal Consistent Ω)
    (h : le D K ∈ Ω) (e : entryTests Z D K C d (allowance (C*monus K D) w) Ω) :
    tailTest Z D K C d w ∈ Ω :=
  charge max (close max (Γ := []) (by simp [Uses]) (allowance_blocks C (monus K D) w d))
    (entries_cost Z D K C d _ max h e)

#print axioms entries_cost
#print axioms tail_of_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
