import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRefinedBareEulerWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedRightPerronSeparation

/-! The literal principal Euler window with its prime-power index summed last. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalMixedPerronColumns

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ComplexQuarticVariation (weightedPhase subst_weightedPhase)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum sum_multiply sum_index_congr termsEqual)
open GaussianRationalFubini (row rowBody row_entry rowSumBody row_sum_at column columnBody
  column_entry columnFirst columnSumBody column_sum_at)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qnegative subst_qnegative)
open GaussianRationalPowerAlgebra (commute_nested qmul_commutative)
open GaussianRationalSumSegments (segment segment_lookup subst_segment)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open PrincipalRightBareEuler (mixedBareValue)
open PrincipalRightEulerHyperbola (eulerBody euler_body_at)
open PrincipalRightEulerRectangular (eulerHead)
open PrincipalRightLiteralEulerRows (subst_eulerHead)
open PrincipalRightRealWeightDifference (weightFloor subst_weightFloor)
open PrincipalRightRefinedBareEulerWindow (mixedWindow mixedRows mixed_row_at subst_mixedRows)
open PrincipalTaylorCommonHead (unitSample subst_unitSample)
open RetainedEulerCutoffClock (cutoffClock subst_cutoffClock)
open RetainedEulerWeightedProduct (logWeight subst_logWeight)
open RetainedRightContourRootSum (rowWeight weightRows weight_lookup subst_weightRows)
open RetainedRightContourValueTransfer (productBody product_at window_index)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The prime-power coefficient includes exactly the unit-character bit of the original prefix. -/
def coefficient (q p N : PTm n) : PTm n := qmul (logWeight p N) (unitSample q N)

ipra_subst coefficient [subst_logWeight,subst_unitSample]

/-- The original mixed bare sample at a single ordinate and positive integer index. -/
def phase (S H T X p j N : PTm n) : PTm n :=
  let K := cutoffClock X (weightFloor p one T) p j (S*H) S
  weightedPhase K p two one j (S*H) S N

ipra_subst phase [subst_cutoffClock,subst_weightFloor,subst_weightedPhase,one,two,PTm.subst_succ,PTm.subst_zero]

theorem mixed_euler_index_at (q S H T X p j i : PTm n) :
    let K := cutoffClock X (weightFloor p one T) p j (S*H) S
    Γ ⊢[PRAAx] inst2 (shiftBody eulerBody) i (PrincipalRightEulerCutoff.data q p K p j (S*H) S) ≐
      qmul (coefficient q p (succ i)) (phase S H T X p j (succ i)) := by
  intro K
  rw [inst2_shiftBody]
  exact (euler_body_at q p K p j (S*H) S (succ i)).eqTrans
    (qmul_associative (logWeight p (succ i)) (unitSample q (succ i)) (phase S H T X p j (succ i))).eqSymm

private def field (k : Fin 8) (x : PTm n) : PTm n := at1 (projections 8 k) x

private theorem subst_field {m : ℕ} (σ : Fin n → PTm m) (k : Fin 8) (x : PTm n) :
    Syn.subst σ (field k x) = field k (Syn.subst σ x) := at1_subst _ _ _

def data (q S H T X p a W : PTm n) : PTm n := pack ![q,S,H,T,X,p,a,W]

ipra_subst data [subst_pack]

private def cellValue (q S H T X p j w N : PTm n) : PTm n :=
  qmul (qnegative w) (qmul (coefficient q p N) (phase S H T X p j N))

ipra_subst cellValue [subst_coefficient,subst_phase,subst_qnegative]

private def cell : PTm 3 :=
  let d := var 2
  cellValue (field 0 d) (field 1 d) (field 2 d) (field 3 d) (field 4 d) (field 5 d)
    (field 6 d+var 0) (entry (field 7 d) (var 0)) (succ (var 1))

private theorem cell_at (q S H T X p a W i k : PTm n) :
    Γ ⊢[PRAAx] inst3 cell i k (data q S H T X p a W) ≐
      cellValue q S H T X p (a+i) (entry W i) (succ k) := by
  let xs : Fin 8 → PTm n := ![q,S,H,T,X,p,a,W]
  have get (v : Fin 8) : Γ ⊢[PRAAx] field v (data q S H T X p a W) ≐ xs v := projections_pack xs v
  simp only [cell,inst3,subst_cellValue,subst_field,subst_entry,PTm.subst_add,PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_congr (cellValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [get 0,get 1,get 2,get 3,get 4,get 5,congrAdd (get 6) (.eqRefl i),
      LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (get 7) (.eqRefl i),.eqRefl (succ k)] using [xs]

private theorem row_factor (q S H T X p a W i : PTm n) :
    let K := cutoffClock X (weightFloor p one T) p (a+i) (S*H) S
    Γ ⊢[PRAAx] row cell i X (data q S H T X p a W) ≐
      qmul (qnegative (entry W i)) (eulerHead q p K p (a+i) (S*H) S X) := by
  intro K
  let D := PrincipalRightEulerCutoff.data q p K p (a+i) (S*H) S
  let w := qnegative (entry W i)
  let F := shiftBody eulerBody
  refine Prf.eqTrans ?_ (sum_multiply F w X D)
  apply LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  let s (u : PTm n) := Syn.shift u
  let k : PTm (n+1) := var 0
  let Δ := lt k (s X) :: Γ.map Fm.shift
  let A := data (s q) (s S) (s H) (s T) (s X) (s p) (s a) (s W)
  let j := s a+s i
  let w' := qnegative (entry (s W) (s i))
  let K' := cutoffClock (s X) (weightFloor (s p) one (s T)) (s p) j (s S*s H) (s S)
  let D' := PrincipalRightEulerCutoff.data (s q) (s p) K' (s p) j (s S*s H) (s S)
  have e := (row_entry (Γ := Δ) cell (s i) k A).eqTrans
    (cell_at (s q) (s S) (s H) (s T) (s X) (s p) (s a) (s W) (s i) k)
  have f := (multiply_body_at (Γ := Δ) F w' k D').eqTrans
    (qmul_congr (.eqRefl _) (mixed_euler_index_at (s q) (s S) (s H) (s T) (s X) (s p) j k))
  simpa only [termsEqual,Δ,k,s,Syn.shift,D,w,A,j,w',K',D',K,subst_pairT,subst_data,
    subst_qnegative,subst_entry,PrincipalRightEulerCutoff.subst_data,subst_cutoffClock,subst_weightFloor,
    PTm.subst_add,PTm.subst_mul,one,PTm.subst_succ,PTm.subst_zero] using e.eqTrans f.eqSymm

/-- The mixed Euler window summed over its native finite prime-power cutoff first by ordinate columns. -/
def columnFold (K y h q S H U T X p : PTm n) : PTm n :=
  let a := monus (S*H) U
  let W := segment (weightRows K y h S H) a (two*U)
  columnFirst cell (two*U) X (data q S H T X p a W)

theorem mixed_window_eq_columns (K y h q S H U T X p : PTm n)
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] mixedWindow K y h q S H U T X p ≐ columnFold K y h q S H U T X p := by
  let a := monus (S*H) U
  let M := two*U
  let W := segment (weightRows K y h S H) a M
  let A := segment (mixedRows q S H T X p) a M
  let B := data q S H T X p a W
  refine Prf.eqTrans ?_ (LeanProofs.IPRA.Analysis.GaussianRationalFubini.fubini cell M X B)
  apply LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (two*s U) :: Γ.map Fm.shift
  let a' := monus (s S*s H) (s U)
  let W' := segment (weightRows (s K) (s y) (s h) (s S) (s H)) a' (two*s U)
  let E := mixedRows (s q) (s S) (s H) (s T) (s X) (s p)
  let A' := segment E a' (two*s U)
  let B' := data (s q) (s S) (s H) (s T) (s X) (s p) a' W'
  have hUs : Δ ⊢[PRAAx] le (s U) (s S*s H) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using hU.shift.wk
  have hi : Δ ⊢[PRAAx] lt i (two*s U) := Prf.hyp0
  have hj := window_index (s S) (s H) (s U) i hUs hi
  have ea := (segment_lookup E a' (two*s U) i hi).eqTrans
    (mixed_row_at (s q) (s S) (s H) (s T) (s X) (s p) (a'+i) hj)
  let w := entry W' i
  let L := cutoffClock (s X) (weightFloor (s p) one (s T)) (s p) (a'+i) (s S*s H) (s S)
  let P := eulerHead (s q) (s p) L (s p) (a'+i) (s S*s H) (s S) (s X)
  have swap : Δ ⊢[PRAAx] qmul w (qnegative P) ≐ qmul (qnegative w) P :=
    (qmul_commutative _ _).eqTrans ((negative_product P w).eqSymm.eqTrans
      ((negative_congr (qmul_commutative _ _)).eqTrans (negative_product w P)))
  have e := (product_at W' A' i).eqTrans ((qmul_congr (.eqRefl _) ea).eqTrans swap)
  have f := (row_sum_at (Γ := Δ) cell i (s X) B').eqTrans
    (row_factor (s q) (s S) (s H) (s T) (s X) (s p) a' W' i)
  simpa only [termsEqual,B,W,A,a,M,Δ,i,s,Syn.shift,B',W',A',a',E,
    subst_data,subst_pairT,subst_segment,subst_weightRows,subst_mixedRows,
    PTm.subst_monus,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero] using e.eqTrans f.eqSymm

/-- Scalar kernel sample after removing the principal prime-power coefficient. -/
def scalarValue (S H T X p j w N : PTm n) : PTm n := qmul w (phase S H T X p j N)

ipra_subst scalarValue [subst_phase]

def scalarBody : PTm 2 :=
  let d := sndT (var 1)
  scalarValue (field 1 d) (field 2 d) (field 3 d) (field 4 d) (field 5 d) (field 6 d+var 0)
    (entry (field 7 d) (var 0)) (fstT (var 1))

private theorem packed_field_at (q S H T X p a W A : PTm n) (k : Fin 8) :
    Γ ⊢[PRAAx] field k (sndT (pairT A (data q S H T X p a W))) ≐
      (![q,S,H,T,X,p,a,W] : Fin 8 → PTm n) k := by
  let B := data q S H T X p a W
  have read : Γ ⊢[PRAAx] field k (sndT (pairT A B)) ≐ field k B := by
    ipra_congr (field k (var 0) : PTm 1) with [snd_pair A B] using [subst_field]
  exact read.eqTrans (projections_pack _ k)

private theorem scalar_body_at (q S H T X p a W N i : PTm n) :
    Γ ⊢[PRAAx] inst2 scalarBody i (pairT N (data q S H T X p a W)) ≐
      scalarValue S H T X p (a+i) (entry W i) N := by
  simp only [scalarBody,inst2,subst_scalarValue,subst_field,subst_entry,PTm.subst_add,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let get := packed_field_at (Γ := Γ) q S H T X p a W N
  ipra_congr (scalarValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [get 1,get 2,get 3,get 4,get 5,congrAdd (get 6) (.eqRefl i),
      LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (get 7) (.eqRefl i),
      fst_pair N (data q S H T X p a W)]

private theorem cell_factor (q S H T X p j w N : PTm n) :
    Γ ⊢[PRAAx] cellValue q S H T X p j w N ≐
      qmul (qnegative (coefficient q p N)) (scalarValue S H T X p j w N) := by
  let c := coefficient q p N
  let f := phase S H T X p j N
  exact (negative_product w (qmul c f)).eqSymm.eqTrans
    ((negative_congr (commute_nested w c f)).eqTrans (negative_product c (qmul w f)))

private theorem column_factor (q S H T X p a W M k : PTm n) :
    let d := data q S H T X p a W
    let N := succ k
    Γ ⊢[PRAAx] column cell k M d ≐
      qmul (qnegative (coefficient q p N)) (sum scalarBody M (pairT N d)) := by
  intro d N
  let C := qnegative (coefficient q p N)
  refine Prf.eqTrans ?_ (sum_multiply scalarBody C M (pairT N d))
  apply LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (s M) :: Γ.map Fm.shift
  let d' := data (s q) (s S) (s H) (s T) (s X) (s p) (s a) (s W)
  let N' := succ (s k)
  let C' := qnegative (coefficient (s q) (s p) N')
  have e := (column_entry (Γ := Δ) cell i (s k) d').eqTrans
    ((cell_at (s q) (s S) (s H) (s T) (s X) (s p) (s a) (s W) i (s k)).eqTrans
      (cell_factor (s q) (s S) (s H) (s T) (s X) (s p) (s a+i) (entry (s W) i) N'))
  have f := (multiply_body_at (Γ := Δ) scalarBody C' i (pairT N' d')).eqTrans
    (qmul_congr (.eqRefl _) (scalar_body_at (s q) (s S) (s H) (s T) (s X) (s p) (s a) (s W) N' i))
  simpa only [termsEqual,d,N,C,Δ,i,s,Syn.shift,d',N',C',subst_data,subst_pairT,subst_qnegative,
    subst_coefficient,PTm.subst_succ] using e.eqTrans f.eqSymm

def scalarData (K y h q S H U T X p N : PTm n) : PTm n :=
  let a := monus (S*H) U
  let W := segment (weightRows K y h S H) a (two*U)
  pairT N (data q S H T X p a W)

ipra_subst scalarData [subst_data,subst_segment,subst_weightRows,two,PTm.subst_succ,PTm.subst_zero]

def scalarWindow (K y h q S H U T X p N : PTm n) : PTm n :=
  sum scalarBody (two*U) (scalarData K y h q S H U T X p N)

theorem scalar_row_at (K y h q S H U T X p N i : PTm n)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hi : Γ ⊢[PRAAx] lt i (two*U)) :
    let j := monus (S*H) U+i
    Γ ⊢[PRAAx] inst2 scalarBody i (scalarData K y h q S H U T X p N) ≐
      scalarValue S H T X p j (rowWeight K y h S H j) N := by
  intro j
  let a := monus (S*H) U
  let W := segment (weightRows K y h S H) a (two*U)
  have hj := window_index S H U i hU hi
  have w : Γ ⊢[PRAAx] entry W i ≐ rowWeight K y h S H j :=
    (segment_lookup _ _ _ _ hi).eqTrans (weight_lookup K y h S H j hj)
  exact (scalar_body_at q S H T X p a W N i).eqTrans (qmul_congr w (.eqRefl _))

def coefficientBody : PTm 2 :=
  let d := sndT (var 1)
  let N := succ (var 0)
  qmul (qnegative (coefficient (field 0 d) (field 5 d) N))
    (sum scalarBody (fstT (var 1)) (pairT N d))

private theorem coefficient_body_at (q S H T X p a W M k : PTm n) :
    let d := data q S H T X p a W
    let N := succ k
    Γ ⊢[PRAAx] inst2 coefficientBody k (pairT M d) ≐
      qmul (qnegative (coefficient q p N)) (sum scalarBody M (pairT N d)) := by
  intro d N
  simp only [coefficientBody,inst2,subst_qmul,subst_qnegative,subst_coefficient,
    subst_field,subst_fstT,subst_sndT,GaussianRationalFiniteSum.subst_sum,subst_pairT,PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let get := packed_field_at (Γ := Γ) q S H T X p a W M
  apply qmul_congr
  · ipra_congr (qnegative (coefficient (var 0) (var 1) (var 2)) : PTm 3)
      with [get 0,get 5,.eqRefl N]
  · exact sum_index_congr scalarBody (fst_pair M d) (congrPairT (.eqRefl _) (snd_pair M d))

def perronData (K y h q S H U T X p : PTm n) : PTm n :=
  let a := monus (S*H) U
  let M := two*U
  pairT M (data q S H T X p a (segment (weightRows K y h S H) a M))

ipra_subst perronData [subst_data,subst_segment,subst_weightRows,two,PTm.subst_succ,PTm.subst_zero]

theorem perron_summand_at (K y h q S H U T X p k : PTm n) :
    Γ ⊢[PRAAx] inst2 coefficientBody k (perronData K y h q S H U T X p) ≐
      qmul (qnegative (coefficient q p (succ k))) (scalarWindow K y h q S H U T X p (succ k)) :=
  coefficient_body_at _ _ _ _ _ _ _ _ _ _

def primePowerPerronFold (K y h q S H U T X p : PTm n) : PTm n :=
  sum coefficientBody X (perronData K y h q S H U T X p)

/-- The mixed right-edge Euler window is exactly the principal coefficient times scalar sampled Perron fold. -/
theorem mixed_window_eq_prime_power_fold (K y h q S H U T X p : PTm n)
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] mixedWindow K y h q S H U T X p ≐ primePowerPerronFold K y h q S H U T X p := by
  let a := monus (S*H) U
  let M := two*U
  let W := segment (weightRows K y h S H) a M
  let d := data q S H T X p a W
  refine (mixed_window_eq_columns K y h q S H U T X p hU).eqTrans ?_
  apply LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  let s (u : PTm n) := Syn.shift u
  let k : PTm (n+1) := var 0
  let Δ := lt k (s X) :: Γ.map Fm.shift
  let a' := monus (s S*s H) (s U)
  let M' := two*s U
  let W' := segment (weightRows (s K) (s y) (s h) (s S) (s H)) a' M'
  let d' := data (s q) (s S) (s H) (s T) (s X) (s p) a' W'
  have e := (column_sum_at (Γ := Δ) cell k M' d').eqTrans
    (column_factor (s q) (s S) (s H) (s T) (s X) (s p) a' W' M' k)
  have f := coefficient_body_at (Γ := Δ) (s q) (s S) (s H) (s T) (s X) (s p) a' W' M' k
  simpa only [termsEqual,perronData,d,W,M,a,Δ,k,s,Syn.shift,d',W',M',a',subst_data,subst_pairT,
    subst_segment,subst_weightRows,PTm.subst_monus,PTm.subst_mul,two,PTm.subst_succ,PTm.subst_zero]
    using e.eqTrans f.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalMixedPerronColumns
