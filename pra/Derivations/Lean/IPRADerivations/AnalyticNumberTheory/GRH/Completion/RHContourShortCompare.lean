import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShortGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridCover

/-! The fixed short grid against the Dirichlet names. The contour
sample enters only the spectral arguments of the quadrature. The
choice of the Taylor stage for the roots remains independent. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShortCompare

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalFiniteSum (sum)
open GeneratedExponentTables (count)
open DecayGridCover (cover_of_cutoff)
open DecayGridPoint (radius_positive)
open MellinBridgePower (mellinPoint atomFactor)
open MellinTwistPrincipal (principalName)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open RHContourFixedMellinPoint (commonRadius point_ready)
open RHContourShortCutoff (bits)
open RHContourShortGrid
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (nameClock)
open WideRightNames (characterNames twistedNames)
open WideRightSchedule (mellin_against_names_wide_on_finer_grid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def spectralPoint (a b j : PTm n) := mellinPoint a b j (b*one) b

ipra_subst spectralPoint [mellinPoint,ComplexLogarithmRemainder.subst_neg,
  PrimeRemainderMellinEulerPower.subst_spectralNumerator]

theorem compare (qF dF bF mF extraF aF jF : PTm 1) (x : PTm n) :
    let q := scalarAt qF x
    let d := scalarAt dF x
    let b := scalarAt bF x
    let m := scalarAt mF x
    let extra := scalarAt extraF x
    let a := scalarAt aF x
    let j := scalarAt jF x
    let g := grid qF dF bF mF extraF
    let r₀ := principalClock b m
    let s := nameClock (precision q d b m extra) b
    let I := atomFactor (spectralPoint a b j) (b*b)
    (Γ ⊢[PRAAx] le one q) → (Γ ⊢[PRAAx] Primes.prime d) →
    (Γ ⊢[PRAAx] par d ≐ one) → (Γ ⊢[PRAAx] gcd q d ≐ one) →
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] le (two*b) a) →
    (Γ ⊢[PRAAx] le a (num 3*b)) → (Γ ⊢[PRAAx] le j (two*b)) →
    (Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g g.logClock (spectralPoint aF bF jF) (bF*bF))
          (panels g (cutoff q b m) x) x))
      (qmul I (qsub (qadd (characterNames q d s a b j (b*one)) (principalName q a b j one r₀))
        (twistedNames q d s a b j (b*one)))) one (unit m)) := by
  intro q d b m extra a j g r₀ s I hq hd odd cop hb left right vert
  let E := unit (bits q b m)
  have lo : Γ ⊢[PRAAx] lt b a := by ipra_le! with [hb,left]
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap one a b :=
    .andI (le_of_lt lo) (by ipra_le! with [left])
  have zeroOffset : scalarAt g.offset x = zero := PTm.subst_zero _
  have cutoffRead : scalarAt g.source.cutoff x = cutoff q b m := subst_cutoff _ _ _ _
  have gridRead : scalarAt g.gridClock x = gridClock q b m extra := subst_gridClock _ _ _ _ _
  have logRead : scalarAt g.logClock x = logClock q d b m extra := subst_logClock _ _ _ _ _ _
  have meshRead : scalarAt g.source.mesh x = mesh q d b m extra := subst_mesh _ _ _ _ _ _
  have horizon : scalarAt g.source.horizon x =
      mesh q d b m extra*pw two (two*(two*scalarAt g.source.cutoff x)) := by
    simp only [g,grid,source,scalarAt,PTm.subst_mul,subst_mesh,PTm.subst_succ,PTm.subst_zero,
      two,one,pw,subst_ap2,q,d,b,m,extra]
  have sz : scalarAt (spectralPoint aF bF jF) x = spectralPoint a b j := subst_spectralPoint _ _ _ _
  have sB : scalarAt (bF*bF) x = b*b := PTm.subst_mul ..
  refine mellin_against_names_wide_on_finer_grid g g.logClock (spectralPoint aF bF jF) (bF*bF)
    (num 3) (precision q d b m extra) r₀ r₀ q d a b one j (commonRadius b) E one (bits q b m) x m one
    hq hd odd cop hb lo right (RHContourShortCutoff.large _ _ _) (RHContourShortCutoff.tail _ _ _)
    (le_refl _) hb gap (le_refl _) (le_refl _) (le_refl _) ?_
    (radius_positive (num 3*b) b (two*b) one hb) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.eqRefl _) (.eqRefl _) ?_ ?_ ?_ ?_
  · rw [cutoffRead,sB]
    exact le_trans (le_add_right _ _) (le_add_right _ _)
  · rw [sz,sB]
    exact point_ready a b j hb lo right vert
  · rw [zeroOffset]
    exact .eqRefl _
  · exact cover_of_cutoff g _ x (by rw [zeroOffset]; exact .eqRefl _) (pw_one_le (unit_positive _) one)
      (by rw [cutoffRead]; exact le_refl _)
  · rw [gridRead,cutoffRead,sB]
    exact le_add_right _ _
  · rw [gridRead]
    ipra_le! using [precision]
  · rw [logRead]
    exact .eqRefl _
  · rw [sz]
    exact .eqRefl _
  · rw [sB]
    exact .eqRefl _
  · rw [meshRead]
    exact .eqRefl _
  · rw [horizon]
    exact le_refl _
  · rw [cutoffRead]
    exact le_refl _
  · rw [cutoffRead]
    exact le_congr (Common.pw_one E).eqSymm (.eqRefl _) (le_refl _)

#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShortCompare
