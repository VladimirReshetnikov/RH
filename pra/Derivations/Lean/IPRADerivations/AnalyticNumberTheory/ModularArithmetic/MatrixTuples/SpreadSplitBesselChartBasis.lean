import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeSummandBasis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselSummands

/-! # Recovering both local ranks from split chart bases

All basis conditions concern the given form, action and frame.
They do not quantify over the stabilizer or over tuple ranks. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalLatticeBox
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalIntegralBlocks (integerRect)
open SpreadDualVolume (dimension)

structure SplitBasis (n : ℕ) where
  basis : PTm n
  projection : PTm n
  coefficients : PTm n
  columns : PTm n
  rows : PTm n
  test : PTm n
  places : PTm n
  indices : PTm n

variable {n : ℕ} {Γ : List (Fm PTm n)} {G J Z p q a t h r k f g u : PTm n}

def SplitBasis.tests (D : SplitBasis n) (G J Z p a t h r k f : PTm n) :=
  summands J D.basis D.projection D.coefficients p a (dimension r k) h f ⋏
    adapted G Z D.basis D.projection D.columns D.rows p a t r k f ⋏
    coversRows G D.basis D.projection D.test D.places D.indices p a (dimension r k) f

def SplitBasis.ranks (D : SplitBasis n) (G J Z p a t h r k f : PTm n) :=
  axisRanks restrictionMap G J Z p a t h r k f (coordinates D.basis D.projection p a (dimension r k) f)

theorem SplitBasis.spec {D : SplitBasis n} (hp : Γ ⊢[PRAAx] le two p)
    (frame : Γ ⊢[PRAAx] integralFrame G J Z a t h)
    (s : Γ ⊢[PRAAx] D.tests G J Z p a t h r k f) :
    let F := D.ranks G J Z p a t h r k f
    Γ ⊢[PRAAx] localRanks keep F.forward F.decode G J Z p a t h
      (Tuple.total p (k+(two*r+one)) f) (params p r k f) F.arg := by
  intro F
  ipra_rw [add_comm k (two*r+one)] using [subst_localRanks,Tuple.subst_total]
  exact axisRanks_spec hp (summand_images hp frame s.andE₁ s.andE₂.andE₁)
    (restrictionMap_separates (le_trans Common.one_le_two hp) frame s.andE₁ s.andE₂.andE₂)

structure ChartBasis (n : ℕ) where
  first : SplitBasis n
  second : SplitBasis n

namespace ChartBasis

variable {C : FrameLattices} {T : FrameLattices.Chart n} {D : ChartBasis n}

def tests (D : ChartBasis n) (C : FrameLattices) (T : FrameLattices.Chart n)
    (g u t q p r k f : PTm n) :=
  let M := inst1 C.motion.level T.address
  let a := C.frameSize t T.address
  let h := inst1 C.complement.degree T.address
  let G := readRect M a a g
  let J := readRect M a (a*h) u
  M ≐ q*p ⋏ D.first.tests G J T.columns q a t h r k f ⋏ D.second.tests G J T.columns p a t h r k f

def localMap (D : SplitBasis n) (C : FrameLattices) (T : FrameLattices.Chart n)
    (g u t p r k f : PTm n) :=
  let M := inst1 C.motion.level T.address
  let a := C.frameSize t T.address
  let h := inst1 C.complement.degree T.address
  D.ranks (readRect M a a g) (readRect M a (a*h) u) T.columns p a t h r k f

theorem ranks (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (cols : Γ ⊢[PRAAx] integerRect T.columns (C.frameSize t T.address) t)
    (s : Γ ⊢[PRAAx] D.tests C T g u t q p r k f) :
    Γ ⊢[PRAAx] C.chartRanks T g u t keep keep q p
      (Tuple.total q (k+(two*r+one)) f) (Tuple.total p (k+(two*r+one)) f) (params q r k f) (params p r k f)
      (localMap D.first C T g u t q r k f) (localMap D.second C T g u t p r k f) := by
  let M := inst1 C.motion.level T.address
  let a := C.frameSize t T.address
  let h := inst1 C.complement.degree T.address
  have frame : Γ ⊢[PRAAx] integralFrame (readRect M a a g) (readRect M a (a*h) u) T.columns a t h :=
    .andI (readRect_integer _ _ _ _) (.andI (readRect_integer _ _ _ _) cols)
  exact .andI s.andE₁ (.andI (SplitBasis.spec hq frame s.andE₂.andE₁) (SplitBasis.spec hp frame s.andE₂.andE₂))

#print axioms ranks

end ChartBasis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
