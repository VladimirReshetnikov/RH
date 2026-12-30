import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorSchedule

/-! # Certifying every fixed vector from the uncontracted map

An equivariant evaluation and a factorization before contracting
the tensor are sufficient for a whole family of first vectors.
The hypotheses on evaluation do not mention these vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 3770000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorSchedule

open_ipra

open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalClassSchedule (valid validList values valueList)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalRowProducts (subst_actRows)
open RationalTensorColumn (inject subst_inject read subst_read fullTable subst_fullTable
  fixed_pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)} {o T A J I D U S : PTm 2}
  {t s m c b r z y G V k p d u L N : PTm n}

def tested (T A J I D U S : PTm 2) (t s m c b r y G V k p d u L : PTm n) :=
  lt (inst2 I t y) c ⋏
  matEq (matMul (read s m (inst2 J t y)) V m (s*m) k)
    (matMul (inst2 T t y) (inst2 U t y) m m k) m k ⋏
  matEq (matMul (matMul (transpose (inst2 A t y) m (r*b)) G (r*b) m m) (inst2 U t y) (r*b) m k)
    (matMul (fullTable S (inst2 D t y) (inst2 I t y) r b p d u) L (r*b) d k) (r*b) k

ipra_subst tested [subst_inst2,subst_matEq,subst_matMul,subst_read,subst_transpose,
  subst_fullTable,PTm.subst_mul]

def tests (T A J I D U S : PTm 2) (N s m c b r y G V k p d u L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    tested T A J I D U S (var 0) (Syn.shift s) (Syn.shift m) (Syn.shift c)
      (Syn.shift b) (Syn.shift r) (Syn.shift y) (Syn.shift G) (Syn.shift V)
      (Syn.shift k) (Syn.shift p) (Syn.shift d) (Syn.shift u) (Syn.shift L))

ipra_subst tests [Syn.subst_shift,Syn.shift_subst,subst_tested]

theorem valid_at (b r p d u : PTm n)
    (a : Γ ⊢[PRAAx] valid o T J I t s m c z y G) :
    Γ ⊢[PRAAx] valid o (raw T) (raw J) (raw I) t s m c z (input m r b c p d u y) G := by
  unfold valid
  ipra_rw [raw_at I t m r b c p d u y,raw_at J t m r b c p d u y,raw_at T t m r b c p d u y]
    using [subst_inst2,subst_matEq,subst_metricGram]
  exact a

theorem valid_input (b r p d u : PTm n)
    (a : Γ ⊢[PRAAx] validList o T J I N s m c z y G) :
    Γ ⊢[PRAAx] validList o (raw T) (raw J) (raw I) N s m c z (input m r b c p d u y) G := by
  unfold validList
  ipra_enter [ht] using [RationalClassSchedule.subst_valid,subst_input]
  exact valid_at _ _ _ _ _ (a.allOpen.wk.impE ht)

theorem values_at (X : PTm 2)
    (a : Γ ⊢[PRAAx] tested T A J I D U S t s m c b r y G V k p d u L) :
    Γ ⊢[PRAAx] values (raw T) (fixedMap A X) (raw J) (raw I) (raw U) (rightTable X D I S)
      t s m c b (input m r b c p d u y) G V k d L := by
  unfold values
  refine .andI ?_ ?_
  · ipra_rw [raw_at T t m r b c p d u y,raw_at J t m r b c p d u y,
      raw_at U t m r b c p d u y] using [subst_matEq,subst_matMul,subst_read]
    exact a.andE₂.andE₁
  · ipra_rw [raw_at I t m r b c p d u y,raw_at U t m r b c p d u y,
      fixed_at A X t m r b c p d u y,right_at X D I S t m r b c p d u y,
      left_at X D I t m r b c p d u y]
      using [subst_matEq,subst_matMul,subst_transpose,subst_inject,subst_actRows]
    exact fixed_pairing (inst2 X t y) a.andE₁ a.andE₂.andE₂

theorem values_input (X : PTm 2)
    (a : Γ ⊢[PRAAx] tests T A J I D U S N s m c b r y G V k p d u L) :
    Γ ⊢[PRAAx] valueList (raw T) (fixedMap A X) (raw J) (raw I) (raw U) (rightTable X D I S)
      N s m c b (input m r b c p d u y) G V k d L := by
  unfold valueList
  ipra_enter [ht] using [RationalClassSchedule.subst_values,subst_input]
  exact values_at X (a.allOpen.wk.impE ht)

#print axioms valid_at
#print axioms valid_input
#print axioms values_at
#print axioms values_input

end LeanProofs.IPRA.Analysis.RationalTensorSchedule
