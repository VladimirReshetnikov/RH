import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShortGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinDirichletPrefix

/-! The shifted seed can use the short-cutoff grid. Its logarithm
precision can be increased independently of the quadrature size. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinShort

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum)
open PrimeRemainderMellinDirichletPrefix (panels mesh_ends_at_cutoff)
open RHContourMellinGrid (ready)
open RHContourMellinPayment (cost ready_of_clocks)
open RHContourMellinTaylor (order)
open RHContourShortCutoff (bits)
open RHContourShortGrid (grid gridClock logClock clock_paid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem final_node (g : Grid) (x T : PTm n)
    (h : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] nodeNum g (panels g T x) x ≐ T*nodeDen g x :=
  (congrAdd (.eqRefl _) ((congrAdd h (.eqRefl _)).eqTrans (zero_add _))).eqTrans
    (mesh_ends_at_cutoff g T x hT)

theorem ready_at (qF dF bF mF extraF : PTm 1) (x M k m : PTm n) :
    let g := grid qF dF bF mF extraF
    let L := bits (scalarAt qF x) (scalarAt bF x) (scalarAt mF x)
    (Γ ⊢[PRAAx] le (cost M L m) (scalarAt extraF x)) →
    (Γ ⊢[PRAAx] le (order M L m) k) →
    (Γ ⊢[PRAAx] ready g (panels g (pw (unit L) one) x) x k M L m) := by
  intro g L hc hk
  let q := scalarAt qF x
  let d := scalarAt dF x
  let b := scalarAt bF x
  let r := scalarAt mF x
  let e := scalarAt extraF x
  have h := RHContourShortGrid.read (Γ := Γ) qF dF bF mF extraF x
  dsimp only at h
  ipra_rcases h as ⟨ho,hv,hp,_,_,hH⟩
  have last := (final_node g x (pw (unit L) one) ho (pw_one_le (unit_positive _) _)).eqTrans
    (congrMul (pw_one _) (.eqRefl _))
  have clk := le_congr (congrAdd hv.eqSymm (.eqRefl _)) hp.eqSymm
    (le_trans (add_le_add_left _ hc) (clock_paid q d b r e))
  have mesh := congrMul (congrMul (.eqRefl (num 4)) (congrAp2 powF hp (.eqRefl two)))
    (.eqRefl (unit (two*(two*unit L))))
  exact ready_of_clocks g _ x k M L m (le_congr last.eqSymm (.eqRefl _) (le_refl _)) clk
    (le_congr mesh.eqSymm hH.eqSymm (le_refl _)) hk

#print axioms final_node
#print axioms ready_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinShort
