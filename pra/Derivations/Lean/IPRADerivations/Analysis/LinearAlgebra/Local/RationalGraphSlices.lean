import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphMap
import IPRADerivations.Core.EvalTactics

/-! # A constant right change of a rectangular polynomial table

Apply the same rational matrix to each coefficient slice, then collect
the coefficients back into a polynomial at each output entry. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry entry_congr sequence subst_sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalLocalInversion (scaleMat subst_scaleMat integral_scale_at)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {h r k t i u d : PTm n}

private def sliceBody : PTm 3 :=
  entry (cell (fstT (var 2)) (var 0) (var 1)) (sndT (var 2))

def slice (A h r u : PTm n) := table sliceBody h r (pairT A u)

ipra_subst slice [subst_table]

theorem slice_at (A u : PTm n) (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] cell (slice A h r u) t i ≐ entry (cell A t i) u := by
  refine (table_lookup sliceBody h r (pairT A u) t i ht hi).eqTrans ?_
  ipra_eval [sliceBody,subst_entry,subst_cell]

private def coefficientBody : PTm 2 :=
  let x := fstT (var 1)
  let indices := sndT (var 1)
  let AB := fstT x
  let sizes := sndT x
  let h := fstT sizes
  let r := fstT (sndT sizes)
  let k := sndT (sndT sizes)
  cell (matMul (slice (fstT AB) h r (var 0)) (sndT AB) h r k) (fstT indices) (sndT indices)

private def changeBody : PTm 3 :=
  sequence coefficientBody (succ (sndT (var 2))) (pairT (fstT (var 2)) (pairT (var 0) (var 1)))

private def changeData (A B h r k : PTm n) :=
  pairT (pairT A B) (pairT h (pairT r k))

/-- Right multiplication by a constant r by k matrix B, through degree d. -/
def changeTable (A B h r k d : PTm n) :=
  table changeBody h k (pairT (changeData A B h r k) d)

ipra_subst changeData
ipra_subst changeTable [subst_table,subst_changeData]

theorem changeTable_at (A B r : PTm n)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) (hu : Γ ⊢[PRAAx] lt u (succ d)) :
    Γ ⊢[PRAAx] entry (cell (changeTable A B h r k d) t i) u ≐
      cell (matMul (slice A h r u) B h r k) t i := by
  let x := changeData A B h r k
  have e : Γ ⊢[PRAAx] cell (changeTable A B h r k d) t i ≐
      sequence coefficientBody (succ d) (pairT x (pairT t i)) := by
    refine (table_lookup changeBody h k (pairT x d) t i ht hi).eqTrans ?_
    ipra_eval [changeBody,subst_sequence]
  refine (entry_congr e (.eqRefl _)).eqTrans ((sequence_decode coefficientBody hu).eqTrans ?_)
  ipra_eval [x,changeData,coefficientBody,subst_cell,subst_matMul,subst_slice]

variable {p q A E W L : PTm n}

theorem weighted_change_at (hp : Γ ⊢[PRAAx] prime p)
    (hE : Γ ⊢[PRAAx] integralRect p (scaleMat q E h L) h L)
    (eq : Γ ⊢[PRAAx] matEq (slice A h k u) (matMul E W h L k) h k)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) (hu : Γ ⊢[PRAAx] lt u (succ d)) :
    Γ ⊢[PRAAx] integral p
      (multiply q (entry (cell (changeTable A (S W L k) h k k d) t i) u)) := by
  ipra_rw [changeTable_at A (S W L k) k ht hi hu] using [subst_integral,subst_multiply]
  exact integral_scale_at (scaled_map_clears_of_eq hp hE eq) ht hi

/-- The coefficient maps may vary with the degree, but share W and its graph basis. -/
def sliceMaps (p q A E W h L k d : PTm n) :=
  let M := entry (Syn.shift E) (var 0)
  Fm.all (lt (var 0) (succ (Syn.shift d)) ⟶
    integralRect (Syn.shift p) (scaleMat (Syn.shift q) M (Syn.shift h) (Syn.shift L))
      (Syn.shift h) (Syn.shift L) ⋏
    matEq (slice (Syn.shift A) (Syn.shift h) (Syn.shift k) (var 0))
      (matMul M (Syn.shift W) (Syn.shift h) (Syn.shift L) (Syn.shift k))
      (Syn.shift h) (Syn.shift k))

ipra_subst sliceMaps [Syn.shift_subst,Syn.subst_shift,subst_entry,subst_scaleMat,
  subst_integralRect,subst_matEq,subst_slice,subst_matMul]

theorem sliceMaps_at (maps : Γ ⊢[PRAAx] sliceMaps p q A E W h L k d)
    (hu : Γ ⊢[PRAAx] lt u (succ d)) :
    Γ ⊢[PRAAx] integralRect p (scaleMat q (entry E u) h L) h L ⋏
      matEq (slice A h k u) (matMul (entry E u) W h L k) h k := by
  ipra_elim maps at u with [hu] using [sliceMaps,subst_entry,subst_scaleMat,
    subst_integralRect,subst_matEq,subst_slice,subst_matMul]

theorem weighted_change (hp : Γ ⊢[PRAAx] prime p)
    (maps : Γ ⊢[PRAAx] sliceMaps p q A E W h L k d)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i k) :
    let C := cell (changeTable A (S W L k) h k k d) t i
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ d)) ⟶
      integral (Syn.shift p) (multiply (Syn.shift q) (entry (Syn.shift C) (var 0)))) := by
  dsimp only
  ipra_enter [hu] with [hp,maps,ht,hi] using [subst_prime,subst_sliceMaps,subst_changeTable,
    subst_S,subst_cell]
  have data := sliceMaps_at maps hu
  exact weighted_change_at hp data.andE₁ data.andE₂ ht hi hu

#print axioms slice_at
#print axioms changeTable_at
#print axioms weighted_change

end LeanProofs.IPRA.Analysis.RationalGraphColumns
