import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedResidueSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedSpatialPrefix

/-! The physical spatial period at each residue uses the exact named
Gaussian observations and the original character parity. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedNamedPeriod

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (column column_sum_at column_entry columnFirst)
open GaussianRationalHorner (qadd qmul subst_qadd subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaGaussianParityVariation renaming sample → weight, subst_sample → subst_weight
open TwistThetaNativeParitySign (parityBit paritySign subst_paritySign)
open TwistThetaResidueClasses (nativeTwist subst_nativeTwist)
open TwistThetaRetainedResidueSum (weightedSum body_at)
open TwistThetaRetainedSpatialFold (args subst_args cell matrix matrix_at subst_parityBit)
open TwistThetaRetainedSpatialPrefix (residueSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairEntry (P U V j p z k r : PTm n) : PTm n :=
  qadd (weight ((k*P+r)*U) V j z p)
    (qmul (paritySign j) (weight (monus (succ k*P) r*U) V j z p))
ipra_subst pairEntry [PTm.subst_succ, PTm.subst_monus]

def weightData (P U V j p z : PTm n) : PTm n := pairVector 5 ![P,U,V,j,p,z]
ipra_subst weightData [pairVector, subst_pairT]

private def pairTemplate : PTm 7 :=
  pairEntry (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (fstT (var 0)) (sndT (var 0))

private def packedPairBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 5 (var 1))) pairTemplate

def pairBody : PTm 2 := inst2 packedPairBody (pairT (var 0) (fstT (var 1))) (sndT (var 1))

theorem pair_at (P U V j p z k r : PTm n) :
    Γ ⊢[PRAAx] inst2 pairBody k (pairT r (weightData P U V j p z)) ≐ pairEntry P U V j p z k r := by
  let x := weightData P U V j p z
  let t := pairT r x
  have read : inst2 pairBody k t = inst2 packedPairBody (pairT k (fstT t)) (sndT t) := by
    change Syn.subst ![k,t] pairBody = _
    simp only [pairBody, subst_inst2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [read]
  have eq := congrInst2 (Γ := Γ) packedPairBody (congrPairT (.eqRefl k) (fst_pair r x)) (snd_pair r x)
  have args : Γ ⊢[PRAAx] inst2 packedPairBody (pairT k r) x ≐
      pairEntry P U V j p z (fstT (pairT k r)) (sndT (pairT k r)) := by
    simpa [inst2, packedPairBody, pairTemplate, x, weightData, subst_fstT, subst_sndT, subst_pairEntry] using
      subst_pairVector_eq (Γ := Γ) pairTemplate (pairT k r) ![P,U,V,j,p,z]
  have simple : Γ ⊢[PRAAx] pairEntry P U V j p z (fstT (pairT k r)) (sndT (pairT k r)) ≐ pairEntry P U V j p z k r := by
    ipra_congr (pairEntry (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl P, .eqRefl U, .eqRefl V, .eqRefl j, .eqRefl p, .eqRefl z, fst_pair _ _, snd_pair _ _]
      using [subst_pairEntry]
  exact eq.eqTrans (args.eqTrans simple)

def period (P K U V j p z r : PTm n) : PTm n := sum pairBody K (pairT r (weightData P U V j p z))
ipra_subst period

def periodData (P K U V j p z : PTm n) : PTm n := pairT K (weightData P U V j p z)
ipra_subst periodData

def periodBody : PTm 2 := sum pairBody (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem period_at (P K U V j p z r : PTm n) :
    Γ ⊢[PRAAx] inst2 periodBody r (periodData P K U V j p z) ≐ period P K U V j p z r := by
  simp only [periodBody, inst2, subst_sum, subst_fstT, subst_sndT, subst_pairT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact GaussianRationalFiniteSum.sum_index_congr pairBody (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

private theorem column_period (q o d c U V p z K r : PTm n) :
    let P := q*d
    let j := parityBit q o
    Γ ⊢[PRAAx] column matrix r K (args q o d c U V p z) ≐
      qmul (nativeTwist q o d c r) (period P K U V j p z r) := by
  intro P j
  unfold period column
  ipra_qsum_congr [_live] using
    [P, j, subst_args, subst_nativeTwist, subst_parityBit, subst_weightData, subst_pairT, PTm.subst_mul]
  ipra_scope k sh Δ shifting [q,o,d,c,U,V,p,z,r]
  have left := matrix_at (Γ := Δ) q' o' d' c' U' V' p' z' k r'
  have right := qmul_congr (Γ := Δ) (.eqRefl (nativeTwist q' o' d' c' r'))
    (pair_at (q'*d') U' V' (parityBit q' o') p' z' k r')
  exact left.eqTrans right.eqSymm

/-- The abstract residue weighting is exactly the signed lattice fold
when fed the named spatial period. -/
theorem weighted_period (q o d c U V p z K : PTm n) :
    Γ ⊢[PRAAx] weightedSum periodBody q o d c (periodData (q*d) K U V (parityBit q o) p z) ≐
      residueSum q o d c U V p z K := by
  unfold weightedSum residueSum columnFirst
  ipra_qsum_congr [_live] using
    [TwistThetaRetainedResidueSum.subst_input, subst_periodData, subst_args, subst_parityBit, subst_pairT]
  ipra_scope r sh Δ shifting [q,o,d,c,U,V,p,z,K]
  have read := (body_at (Γ := Δ) periodBody q' o' d' c'
    (periodData (q'*d') K' U' V' (parityBit q' o') p' z') r).eqTrans
    (qmul_congr (.eqRefl _) (period_at (q'*d') K' U' V' (parityBit q' o') p' z' r))
  exact read.eqTrans (column_period q' o' d' c' U' V' p' z' K' r).eqSymm

#print axioms weighted_period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedNamedPeriod
