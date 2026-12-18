import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramTables

/-! # Two congruence blocks at one modulus

Use the last two blocks of f rows in a lift with four blocks.
Each of the 2f rows is congruent to a linear combination of the
first 2f rows modulo q. This gives index q^(2f) without requiring
any single congruence modulo the square of q. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open MomentParameters (rowValues)
open RationalMatrixFamilies.PairScan (parameters)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q f : PTm n}

def EntryCongruence.paired (z : EntryCongruence n) (k f q : PTm n) : EntryIndex n :=
  .factor (z.factor (two*f) (two*f) q k)

theorem EntryCongruence.check_paired (z : EntryCongruence n) {R k : PTm n}
    (ok : Γ ⊢[PRAAx] z.check R k (two*f) (two*f) q) :
    Γ ⊢[PRAAx] (z.paired k f q).check R k f (pw q two) := by
  have h := z.check_factor R k (by ipra_ring : Γ ⊢[PRAAx] two*(two*f) ≐ two*f+two*f) ok
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁
    (le_congr (by ipra_pow_eq) (.eqRefl _) h.andE₂.andE₂.andE₂)))

namespace TraceDiagram

structure PairedRows (n : ℕ) extends Witness n where
  leftIndex : EntryCongruence n
  rightIndex : EntryCongruence n

def pairedData (d : TraceDiagram n) (r : PairRow n) (z : PairedRows n) (q : PTm n) :=
  let h := two*r.f
  d.geometry false r z.toWitness ⋏ le one r.x.cut.term ⋏ le one r.y.cut.term ⋏
    z.leftIndex.check d.left.R (d.left.m+d.left.k) h h q ⋏
    z.rightIndex.check d.right.R (d.right.m+d.right.k) h h q

def withIndices (d : TraceDiagram n) (r : PairRow n) (z : PairedRows n) (q : PTm n) : Diagonal n :=
  ⟨z.toWitness,z.leftIndex.paired (d.left.m+d.left.k) r.f q,
    z.rightIndex.paired (d.right.m+d.right.k) r.f q⟩

theorem paired_diagonal {d : TraceDiagram n} {r : PairRow n} {z : PairedRows n}
    (h : Γ ⊢[PRAAx] d.pairedData r z q) :
    Γ ⊢[PRAAx] d.diagonal r (d.withIndices r z q) (pw q two) :=
  .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁
    (.andI (z.leftIndex.check_paired h.andE₂.andE₂.andE₂.andE₁)
      (z.rightIndex.check_paired h.andE₂.andE₂.andE₂.andE₂))))

def pairedRows (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) (J u q : PTm n)
    (z : PairedRows (n+1)) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (d.output false c K).read (var 0) (Syn.shift u)
    (d.read (var 0) (Syn.shift u)).pairedData r z (Syn.shift q))

theorem paired_table {s : MomentParameters n} {H : PTm n}
    (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) (J M B l y v cfg x q : PTm n)
    (z : PairedRows (n+1)) (h : Γ ⊢[PRAAx] s.ready H) :
    let u := parameters M B H s.m l y v cfg (rowValues s.k s.f s.level s.N x)
    (Γ ⊢[PRAAx] d.pairedRows c K J u q z) →
    (Γ ⊢[PRAAx] (d.output false c K).sameTable J u (pw q (two*s.f))) := by
  intro u rows
  let r := (d.output false c K).read (var 0) (Syn.shift u)
  let t := d.read (var 0) (Syn.shift u)
  have e : Γ ⊢[PRAAx] pw q (two*s.f) ≐ pw (pw q two) s.f := by ipra_pow_eq
  ipra_rw [e] using [PairRow.subst_sameTable]
  refine d.same_table c K J M B l y v cfg x (pw q two) (t.withIndices r z (Syn.shift q)) h
    (.allI (.impI ?_))
  rw [show Syn.shift (pw q two) = pw (Syn.shift q) two by simp [Syn.shift]]
  exact paired_diagonal (rows.allOpen.wk.impE Prf.hyp0)

#print axioms EntryCongruence.check_paired
#print axioms paired_table

end TraceDiagram

end LeanProofs.IPRA.Analysis.PairedDiscriminants
