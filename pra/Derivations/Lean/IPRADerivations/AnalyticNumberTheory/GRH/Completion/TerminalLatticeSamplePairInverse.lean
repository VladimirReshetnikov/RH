import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairCalibration
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorCover

/-! A separated list of m approximate roots covers every other
approximate root. Assign each of the m points to a solver slot.
The inverse of this finite injection gives a concrete index for
the extra point, even if the solver list was unordered. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open FiniteInjectionInverse (preimage preimage_spec)
open private subst_preimage from IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.FiniteInjectionInverse
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalProductWitness (selected)
open GaussianRationalSeparatedDeflation (separation)
open TerminalGeneratorCover (permutation body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def index (A Z m R x : PTm n) :=
  preimage TerminalGeneratorCover.body m (TerminalGeneratorCover.data A Z m R)
    (GaussianRationalProductWitness.selected Z m x one R)

ipra_subst index [subst_preimage,TerminalGeneratorCover.subst_data,GaussianRationalProductWitness.subst_selected]

theorem inverse (A Z m Q R x : PTm n)
    (ha : Γ ⊢[PRAAx] length A ≐ m) (hq : Γ ⊢[PRAAx] le one Q)
    (sep : Γ ⊢[PRAAx] separation A Q) (late : Γ ⊢[PRAAx] lt (two*Q) R)
    (p : Γ ⊢[PRAAx] TerminalGeneratorProduct.paired A Z m R)
    (hs : Γ ⊢[PRAAx] lt (GaussianRationalProductWitness.selected Z m x one R) m)
    (e : Γ ⊢[PRAAx] distanceBounded x (entry Z (GaussianRationalProductWitness.selected Z m x one R)) one R) :
    let j := index A Z m R x
    Γ ⊢[PRAAx] lt j m ⋏ distanceBounded (entry A j) x (one+one) R := by
  intro j
  have hr := le_trans (Common.one_le_succ _) late
  have bij := permutation A Z m Q R ha hq hr sep late p
  have w := preimage_spec _ _ _ _ bij.andE₁ bij.andE₂ hs
  have hj : Γ ⊢[PRAAx] lt j m := w.andE₁
  ipra_specialize p at j as v with [hj] using [TerminalGeneratorProduct.paired]
  have b := (body_at (Γ := Γ) A Z m R j).eqSymm.eqTrans w.andE₂
  have c := distance_congr (.eqRefl _) (entry_congr (.eqRefl Z) b) (.eqRefl _) (.eqRefl _) v.andE₂
  exact .andI hj (distance_triangle_same _ _ _ _ _ _ hr c (distance_symmetric _ _ _ _ hr e))

#print axioms inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
