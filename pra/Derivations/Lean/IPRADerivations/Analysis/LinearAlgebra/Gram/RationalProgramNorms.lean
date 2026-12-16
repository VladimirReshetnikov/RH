import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProgramGains
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGaugeSize

/-! # From one norm estimate per term to the pair witness

The local test keeps the original index of the term. Reading the
row supplies the two clearings and the joint determinant gain, so
the norm inputs need no common denominator or second matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open RationalMatrixFamilies (PairData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {cfg : PTm 1} {out piece left right : PTm 2}
variable {N w u b C A v z H X Y s P t i j l m : PTm n}

def localSize (r : PairRow n) (x : Cut n) (H X s P v t C : PTm n) :=
  PairData.sizeTest H X s P (pw (pw r.M (two*x.rank*r.f)*x.maximum r.N r.f) r.k)
    v t (C*pw x.index r.k)

private theorem size_at (r : PairRow n) (x : Cut n) {G V U : PTm n}
    (hk : Γ ⊢[PRAAx] r.k ≐ two*quo r.k two) (ht : Γ ⊢[PRAAx] le one r.T)
    (scale : Γ ⊢[PRAAx] r.T ≐ x.index*x.weight)
    (g : G = pw (x.gauge r.M r.N r.f) (quo r.k two))
    (hv : Γ ⊢[PRAAx] V ≐ v) (hu : Γ ⊢[PRAAx] U ≐ C*pw r.T r.k)
    (h : Γ ⊢[PRAAx] r.localSize x H X s P v t C) :
    Γ ⊢[PRAAx] PairData.sizeTest H X s P G V t U := by
  rw [g]
  ipra_rw [hv,hu] using [PairData.subst_sizeTest]
  exact x.size_test hk ht scale h

theorem same_match (a : PairRow 2)
    (h : Γ ⊢[PRAAx] a.sameTable N u z) (hw : Γ ⊢[PRAAx] lt w N)
    (ho : Γ ⊢[PRAAx] inst2 out w u ≐ i) (hp : Γ ⊢[PRAAx] inst2 piece w u ≐ j)
    (hl : Γ ⊢[PRAAx] inst2 left w u ≐ l) (hr : Γ ⊢[PRAAx] inst2 right w u ≐ m) :
    let p := a.programs cfg out piece left right
    let r := a.read w u
    (Γ ⊢[PRAAx] inst1 cfg u ≐ sameData (pw z r.k) v C) →
    (Γ ⊢[PRAAx] r.k ≐ two*quo r.k two) →
    (Γ ⊢[PRAAx] r.localSize r.x.cut H X s P v t C) →
    (Γ ⊢[PRAAx] r.localSize r.y.cut H Y s P v t C) →
    (Γ ⊢[PRAAx] p.diagonal.matchesPair H X Y s P t N u i j l m w) := by
  intro p r config hk hx hy
  have hrow := a.same_gain (out := out) (piece := piece) (left := left) (right := right) h hw config hk
  unfold cleared at hrow
  ipra_rcases hrow as ⟨⟨ht,sx,sy⟩,g⟩
  obtain ⟨_,den,_,_,gx,gy⟩ := a.evaluate cfg out piece left right w u
  have read := sameProgram_at p.d p.T w config
  have hu := read.andE₂.andE₂.andE₁
  have hv := read.andE₂.andE₂.andE₂
  unfold p at hu
  rw [den] at hu
  refine PairData.matchesPair_of_gain (p := p.diagonal) hw ho hp hl hr g ?_ ?_
  · exact r.size_at r.x.cut hk ht sx gx hv hu hx
  · exact r.size_at r.y.cut hk ht sy gy hv hu hy

theorem mixed_match (a : PairRow 2)
    (h : Γ ⊢[PRAAx] a.mixedTable N u) (hw : Γ ⊢[PRAAx] lt w N)
    (ho : Γ ⊢[PRAAx] inst2 out w u ≐ i) (hp : Γ ⊢[PRAAx] inst2 piece w u ≐ j)
    (hl : Γ ⊢[PRAAx] inst2 left w u ≐ l) (hr : Γ ⊢[PRAAx] inst2 right w u ≐ m) :
    let p := a.programs cfg out piece left right
    let r := a.read w u
    let low := eqb r.rank zero
    let V := sel low (pw (pw b (r.k*r.f)) (num 4)) v
    let U := sel low C A
    (Γ ⊢[PRAAx] inst1 cfg u ≐ mixedData b (r.k*r.f) r.M C A v) →
    (Γ ⊢[PRAAx] r.k ≐ two*quo r.k two) →
    (Γ ⊢[PRAAx] r.localSize r.x.cut H X s P V t U) →
    (Γ ⊢[PRAAx] r.localSize r.y.cut H Y s P V t U) →
    (Γ ⊢[PRAAx] p.mixed.matchesPair H X Y s P t N u i j l m w) := by
  intro p r low V U config hk hx hy
  have hrow := a.mixed_gain (out := out) (piece := piece) (left := left) (right := right) h hw config hk
  unfold cleared at hrow
  ipra_rcases hrow as ⟨⟨ht,sx,sy⟩,g⟩
  obtain ⟨_,den,rankEq,_,gx,gy⟩ := a.evaluate cfg out piece left right w u
  have hu := mixed_u_at p.d p.T p.rank w config
  have hv := mixed_v_at p.d p.T p.rank w config
  unfold p at hu hv
  rw [rankEq,den] at hu
  rw [rankEq] at hv
  refine PairData.matchesPair_of_gain (p := p.mixed) hw ho hp hl hr g ?_ ?_
  · exact r.size_at r.x.cut hk ht sx gx hv hu hx
  · exact r.size_at r.y.cut hk ht sy gy hv hu hy

#print axioms same_match
#print axioms mixed_match

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
