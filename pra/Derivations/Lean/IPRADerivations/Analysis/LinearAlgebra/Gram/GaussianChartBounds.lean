import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianTraceLists
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairChartRanks

/-! # The common width bound from local stabilizer ranks

Use the same pair of target lists for both coordinates and both
masks. The two encoders and their decoders may depend on the chart
at the current row. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_le)
open GaussianMatrixEnergy (KeyedTerms)
open RationalMatrixFamilies.PairScan (RankTarget ChartMaps)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure RankLists (n : ℕ) where
  realDiagonal : ChartMaps n
  imagDiagonal : ChartMaps n
  realMixed : ChartMaps n
  imagMixed : ChartMaps n

namespace TraceList

variable (u : TraceList n) (S : ScanReference n) (a : MomentParameters n)
  (ℓ : PTm n) (mix : Bool) (c : Cut 2) (tag X : PTm 2) (N M z y : PTm n)

def reductions (D : RankTarget n) (A : ChartMaps n) :=
  let v := u.scan S a ℓ mix c tag X N M z y
  let K := RationalMatrixFamilies.PairScan.filter mix tag X one
  u.terms.reductions u.lattices K v.rows v.input (succ a.ρ) D A

theorem width_le {G : PTm n} {D : RankTarget n} {A : ChartMaps n} (valid : Γ ⊢[PRAAx] D.valid)
    (ok : Γ ⊢[PRAAx] u.lists S a ℓ mix c tag X N M z y G)
    (maps : Γ ⊢[PRAAx] u.reductions S a ℓ mix c tag X N M z y D A) :
    Γ ⊢[PRAAx] le (u.width S a ℓ mix c tag X N M z y) D.capacity :=
  RationalMatrixFamilies.PairScan.TermTable.spanSize_le_of_reductions valid ok maps

end TraceList

namespace TraceLists

variable (u : TraceLists n) (S : ScanReference n) (a : MomentParameters n)
  (ℓ M : PTm n) (c d : Cut 2) (p : KeyedTerms n)

def reductions (D : RankTarget n) (A : RankLists n) :=
  let test := fun (v : TraceList n) mix e Y y =>
    v.reductions S a ℓ mix e p.labels Y p.length M p.labelArg y D
  test u.realDiagonal false c p.real p.realArg A.realDiagonal ⋏
    test u.imagDiagonal false d p.imag p.imagArg A.imagDiagonal ⋏
    test u.realMixed true c p.real p.realArg A.realMixed ⋏
    test u.imagMixed true d p.imag p.imagArg A.imagMixed

theorem width_le {G : PTm n} {D : RankTarget n} {A : RankLists n} (valid : Γ ⊢[PRAAx] D.valid)
    (ok : Γ ⊢[PRAAx] u.tests S a ℓ M c d p G)
    (maps : Γ ⊢[PRAAx] u.reductions S a ℓ M c d p D A) :
    Γ ⊢[PRAAx] le (u.reference S a ℓ M c d p).width D.capacity := by
  have bound (t : TraceList n) (mix : Bool) (e : Cut 2) (Y : PTm 2) (y : PTm n) (r : ChartMaps n) :=
    t.width_le S a ℓ mix e p.labels Y p.length M p.labelArg y (G := G) (A := r) valid
  exact maximum_le
    (maximum_le (bound _ _ _ _ _ A.realDiagonal ok.andE₁.andE₁ maps.andE₁)
      (bound _ _ _ _ _ A.imagDiagonal ok.andE₂.andE₁.andE₁ maps.andE₂.andE₁))
    (maximum_le (bound _ _ _ _ _ A.realMixed ok.andE₂.andE₂.andE₁.andE₁ maps.andE₂.andE₂.andE₁)
      (bound _ _ _ _ _ A.imagMixed ok.andE₂.andE₂.andE₂.andE₁ maps.andE₂.andE₂.andE₂))

#print axioms width_le

end TraceLists

end LeanProofs.IPRA.Analysis.PairedDiscriminants
