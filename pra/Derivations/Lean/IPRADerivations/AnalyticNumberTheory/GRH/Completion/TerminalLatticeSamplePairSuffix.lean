import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairBoundary

/-! A scalar in the full pool at any address on or after the
start of the integer interval is its own conjugate partner,
including the repeated final address. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalDistanceOrder (distance_congr)
open TerminalContext (Uses Consistent close)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem interval_offset (L m N j : PTm n) (hl : Γ ⊢[PRAAx] le (length L) j)
    (hj : Γ ⊢[PRAAx] lt j (length (library L m N))) :
    Γ ⊢[PRAAx] lt (monus j (length L)) (succ (pairT N N)) := by
  let a := monus j (length L)
  let b := succ (pairT N N)
  have h : Γ ⊢[PRAAx] lt (length L+a) (length L+b) :=
    lt_congr (eq_add_of_le hl) ((library_size L m N).eqTrans (add_succ _ _).eqSymm) hj
  have e : Γ ⊢[PRAAx] monus (succ a+length L) (b+length L) ≐ zero :=
    (congrMonus (by ipra_ring : Γ ⊢[PRAAx] succ (length L+a) ≐ succ a+length L)
      (add_comm (length L) b)).eqSymm.eqTrans h
  exact (monus_add_add _ _ _).eqSymm.eqTrans e

theorem suffix_distance (F m L N u i j E R : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hl : Γ ⊢[PRAAx] le (length L) j)
    (hR : Γ ⊢[PRAAx] le one R) :
    let W := pool F m (library L m N) u
    let z := evaluation W m i j
    (Γ ⊢[PRAAx] lt j (succ (fstT W))) → (Γ ⊢[PRAAx] distanceBounded (point z) z E R) := by
  intro W z hj
  have h := lt_congr (.eqRefl _) (congrSucc (pool_size _ _ _ _)) hj
  ipra_rcases lt_succ_cases h as inside | last with [hi,hl,hR]
  · have a := interval_offset L m N j hl inside
    have b := target_congr m i (get_congr W (eq_add_of_le hl))
    exact distance_congr (point_congr b.eqSymm) b.eqSymm (.eqRefl _) (.eqRefl _)
      (interval_distance F m L N u i _ E R hi a hR)
  · have b := (target_congr m i (get_congr W last)).eqTrans (boundary_value F m L N u i)
    exact distance_congr (point_congr b.eqSymm) b.eqSymm (.eqRefl _) (.eqRefl _)
      (interval_distance F m L N u i _ E R hi (le_refl _) hR)

#print axioms interval_offset
#print axioms suffix_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
