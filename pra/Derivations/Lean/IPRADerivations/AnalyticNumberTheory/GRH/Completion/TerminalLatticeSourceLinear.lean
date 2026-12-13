import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceLinearGap

/-! Recover the full complex signal from a coarser test, with
accuracy depending only on the individual column spacing. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open RationalGaussianEmbedding (embed embed_congr scalarOne)
open TerminalCrossScalar (rows shaped subst_rows)
open TerminalGeneratorHankel (images)
open TerminalLatticeMixed (orbit action coordinates matched joint_error joint exactMoment height numerical)
open TerminalLatticeCyclic (moments subst_moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalLatticeMixed (requestAt subst_requestAt subst_numerical testedTable
  samples samples_of_table)

open TerminalLatticeMixed (spacing cofactor scaled charged localRow price sampleAt subst_sampleAt)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalSupMetric (denominatorOf)
open TerminalLatticeJoint (charged_target)

open TerminalLatticeMixed (sample_of_table multiplier subst_orbit subst_action)

def coarseReading (p c F G m j B : PTm n) :=
  let X := action c (rows F m) G m
  TerminalLatticeMixed.observed (multiplier p X m j) B (coordinates c G m B) m j
    (linearGap (spacing (orbit X m j) m))

def coarseTests (p c F G m L r : PTm n) :=
  Fm.all (le (var 0) (Syn.shift L) ⟶ le one (var 0) ⟶
    coarseReading (Syn.shift p) (Syn.shift c) (Syn.shift F) (Syn.shift G)
      (Syn.shift m) (var 0) (observed (Syn.shift F) (Syn.shift m) (Syn.shift r)))

ipra_subst coarseReading [subst_rows]
ipra_subst coarseTests [Syn.subst_shift,Syn.shift_subst]

theorem upgrade (p c F G m L j B : PTm n) (hj : Γ ⊢[PRAAx] lt j L)
    (num : Γ ⊢[PRAAx] numerical G m B (targetTable F G m L) j
      (requestAt p c (rows F m) G m one (rowMargin (action c (rows F m) G m) m L) j))
    (s : Γ ⊢[PRAAx] coarseReading p c F G m j B) :
    Γ ⊢[PRAAx] sampleAt p c (rows F m) G B m one (rowMargin (action c (rows F m) G m) m L) j := by
  refine sample_of_table _ _ _ _ _ _ _ _ _ _ (rowMargin_pos _ _ _) (.andI num ?_)
  unfold TerminalLatticeMixed.arithmeticRow
  ipra_enter [hi] with [hj,num,s] using [subst_rows,RationalArithmetic.subst_multiply]
  ipra_scope i sh Δ shifting [p,c,F,G,m,L,j,B]
  ipra_specialize num at i as e with [hi] using [numerical]
  unfold coarseReading at s
  ipra_specialize s at i as a with [hi] using [TerminalLatticeMixed.observed]
  let X := action c' (rows F' m') G' m'
  have h := price_paid p' X m' j' one L' hj
  have hd := TerminalLatticeMixed.positive (Γ := Δ) (multiplier p' X m' j') m' one _ (rowMargin_pos X m' L')
  have d := shared_error _ _ _ _ _ _ _ _ _ hd e
  refine linear_integer _ _ _ _ _ _ _ ?_ h d a
  exact le_congr (congrSucc (congrSnd (charged_target _ _ _ _ _ _ _ _ hi hj).eqSymm))
    (.eqRefl _) (TerminalLatticeMixed.spacing_bound _ _ _ _ hi)

theorem upgrade_all (p c F G m L r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) (shape : Γ ⊢[PRAAx] rowShape G m zero)
    (hr : Γ ⊢[PRAAx] le (finiteCost p c F G m L) r)
    (s : Γ ⊢[PRAAx] coarseTests p c F G m L r) :
    Γ ⊢[PRAAx] positiveReadings p c F G m L r := by
  have w := certified_window _ _ _ _ _ _ _ _ _ hm int rank shape (rowMargin_pos _ _ _) hr
  unfold positiveReadings
  ipra_enter [hj,hpos] with [w,s] using [subst_rows]
  ipra_scope j sh Δ
  have k := Order.succ_le_succ hj
  ipra_specialize w at j as e with [k] using [window,subst_rows]
  ipra_specialize s at j as a with [hj,hpos] using [coarseTests]
  exact upgrade _ _ _ _ _ _ _ _ k e a

#print axioms upgrade
#print axioms upgrade_all

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
