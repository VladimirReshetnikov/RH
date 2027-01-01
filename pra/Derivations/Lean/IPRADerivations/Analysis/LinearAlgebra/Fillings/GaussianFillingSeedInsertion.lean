import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranch
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeed
import IPRADerivations.Foundations.SequenceEntries

/-! # Inserting the last row in an increasing seed

On the support of the source seed the decoded selectors agree with
the prescribed filling. Extending them therefore gives the same column
in the target. Summing against the unit Gram entry avoids computing
the ordinal of either filling. -/

set_option autoImplicit false
set_option maxHeartbeats 118000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (entriesEqual subst_entriesEqual entries_at)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_congr point_one)
open GaussianRationalFiniteProduct (product_canonical)
open GaussianRationalHorner (qmul qzero subst_qzero canonical_congr)
open GaussianRationalLagrangeCardinals (delta_equal)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData sum_scale_of)
open GaussianRationalProductAlgebra (product_one_of_terms)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_zero_right qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarColumnSelection (cell_congr)
open SpreadCodedMatrixAlgebra (matId_at)
open SpreadMatrixTrace (same row)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid decodedFilling subst_decodedFilling
  decoded_valid increasingFillings increasing_filling_at diagramHeights subst_diagramHeights height_at
  increasingFilling subst_increasingFilling increasing_filling_column decoded_increasing_filling
  identity_filling_zero)
open TerminalFillingIdentityMinor (identity_minor_one)
open TerminalFillingProductAction (fillingValid subst_fillingValid height subst_height subst_dimension
  retainedFillingCount subst_retainedFillingCount)
open TerminalWeylCoefficientSplit (identityMinor identityFilling identity_filling_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d P Q i j k h m : PTm n}

namespace GaussianFillingAction

theorem seedAt_at (D d P : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (seedAt D d P) i zero ≐
      value D (identityInputs D d) (decodedFilling D d i) P d := by
  let Y := sequence (var 1) one P
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have first : Γ ⊢[PRAAx] entry Y zero ≐ P := sequence_decode (var 1) hz
  refine (matrix_at D (identityInputs D d) d (increasingFillings D d) Y hi hz).eqTrans ?_
  ipra_rw [increasing_filling_at D d i hi,first] using [subst_value]

theorem seedAt_identity (hd : Γ ⊢[PRAAx] fillingValid D d) (hp : Γ ⊢[PRAAx] diagramRowValid D P d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (seedAt D d P) i zero ≐
      identityFilling (decodedFilling D d i) P (diagramHeights D d) d :=
  (seedAt_at D d P hi).eqTrans (identity_value _ _ _ _ _ (identityInputs_identities D d)
    (decoded_valid D d i hd) hp)

theorem seedAt_nonzero_entries (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (inc : Γ ⊢[PRAAx] increasingFilling D P d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (nz : Γ ⊢[PRAAx] neg (cell (seedAt D d P) i zero ≐ qzero)) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entriesEqual (entry (decodedFilling D d i) k) (entry P k) (height (entry D k)) := by
  unfold entriesEqual
  ipra_enter [hl] with [hd,hp,inc,hi,nz,hk] using [subst_fillingValid,subst_diagramRowValid,
    subst_increasingFilling,subst_retainedFillingCount,subst_cell,subst_seedAt,subst_qzero,
    subst_decodedFilling,subst_entry,subst_height]
  ipra_scope l sh Δ shifting [D,d,i,P,k]
  refine .orE (eq_or_ne (entry (entry (decodedFilling D' d' i') k') l) (entry (entry P' k') l))
    Prf.hyp0 ?_
  exact .botE _ (nz.wk.impE ((seedAt_identity hd.wk hp.wk hi.wk).eqTrans
    (identity_filling_zero (k := k') (l := l) (decoded_increasing_filling hi.wk) inc.wk
      (.andI hk.wk (.andI hl.wk Prf.hyp0)))))

private theorem identity_factor (inc : Γ ⊢[PRAAx] increasingFilling D Q d)
    (hk : Γ ⊢[PRAAx] lt k d)
    (e : Γ ⊢[PRAAx] entriesEqual (entry Q k) (entry P k) (height (entry D k))) :
    Γ ⊢[PRAAx] identityMinor (entry Q k) (entry P k) (entry (diagramHeights D d) k) ≐ qone := by
  ipra_rw [height_at D d k hk]
  exact identity_minor_one _ _ _ (increasing_filling_column inc hk) e

theorem seedAt_nonzero_one (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (inc : Γ ⊢[PRAAx] increasingFilling D P d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (nz : Γ ⊢[PRAAx] neg (cell (seedAt D d P) i zero ≐ qzero)) :
    Γ ⊢[PRAAx] cell (seedAt D d P) i zero ≐ qone := by
  refine (seedAt_identity hd hp hi).eqTrans (product_one_of_terms _ _ _ ?_)
  ipra_enter [hk] with [hd,hp,inc,hi,nz] using [subst_fillingValid,subst_diagramRowValid,
    subst_increasingFilling,subst_retainedFillingCount,subst_cell,subst_seedAt,subst_qzero,
    subst_decodedFilling,subst_diagramHeights]
  refine (identity_filling_body_at _ _ _ _).eqTrans ?_
  exact identity_factor (decoded_increasing_filling hi) hk
    (seedAt_nonzero_entries hd hp inc hi nz hk)

#print axioms seedAt_at
#print axioms seedAt_identity
#print axioms identity_factor
#print axioms seedAt_nonzero_entries
#print axioms seedAt_nonzero_one

end GaussianFillingAction

namespace GaussianFillingBranch

open GaussianFillingAction (seedAt subst_seedAt seedAt_at seedAt_gram seedAt_nonzero_entries
  seedAt_nonzero_one identityInputs matrix_at subst_value)

theorem selector_congr {H : PTm n} (m : PTm n) (lo : Γ ⊢[PRAAx] le h H)
    (hi : Γ ⊢[PRAAx] le H (succ h)) (e : Γ ⊢[PRAAx] entriesEqual P Q h) :
    Γ ⊢[PRAAx] selector P h H m ≐ selector Q h H m := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hj] with [lo,hi,e] using [subst_selector,subst_entriesEqual,subst_entry]
  ipra_scope j sh Δ shifting [h,P,Q,m]
  ipra_cases (lt_or_le j h') as [old,last] with [lo,hi,e,hj]
  · exact ipra_chain [selector_prefix _ _ lo old, entries_at _ _ _ _ e old, ← selector_prefix _ _ lo old]
  · have eq := le_antisymm (Order.le_of_lt_succ (lt_of_lt_of_le hj hi)) last
    have more := lt_of_le_of_lt last hj
    ipra_rw [eq] using [subst_entry]
    exact (selector_last P' m' more).eqTrans (selector_last Q' m' more).eqSymm

theorem embedded_of_seed_ne_zero (ha : Γ ⊢[PRAAx] fillingValid A d)
    (b : Γ ⊢[PRAAx] branches A D d) (hp : Γ ⊢[PRAAx] diagramRowValid A P d)
    (inc : Γ ⊢[PRAAx] increasingFilling A P d) (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount A d))
    (nz : Γ ⊢[PRAAx] neg (cell (seedAt A d P) j zero ≐ qzero)) :
    Γ ⊢[PRAAx] entry (embedded A D d) j ≐ extend A D P d := by
  refine (embedded_entry D hj).eqTrans (sequence_eq_of_entries _ _ _ _ _ ?_)
  ipra_enter [hk] with [ha,b,hp,inc,hj,nz] using [subst_fillingValid,subst_branches,
    subst_diagramRowValid,subst_increasingFilling,subst_retainedFillingCount,subst_cell,
    subst_seedAt,subst_qzero,subst_decodedFilling,subst_extend,subst_entry]
  have s := branch_at b hk
  exact ipra_chain [extend_at _ _ _ hk,selector_congr _ s.andE₁ s.andE₂.andE₁
    (seedAt_nonzero_entries ha hp inc hj nz hk),← extend_at _ _ _ hk]

private theorem insert_seed_term (ha : Γ ⊢[PRAAx] fillingValid A d)
    (b : Γ ⊢[PRAAx] branches A D d) (hp : Γ ⊢[PRAAx] diagramRowValid A P d)
    (inc : Γ ⊢[PRAAx] increasingFilling A P d) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount A d)) :
    let k := retainedFillingCount A d
    let S := seedAt A d P
    let T := seedAt D d (extend A D P d)
    Γ ⊢[PRAAx] qmul (cell (embedding A D d) i j) (cell S j zero) ≐
      qmul (cell T i zero) (qmul (cell (adjoint S k one) zero j) (cell S j zero)) := by
  intro k S T
  ipra_cases eq_or_ne (cell S j zero) qzero as [z,nz] with [ha,b,hp,inc,hi,hj]
  · exact ipra_chain [qmul_congr (.eqRefl _) z,qmul_zero_right _,← qmul_zero_right _,
      qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) z).eqTrans (qmul_zero_right _)).eqSymm]
  · have u := seedAt_nonzero_one ha hp inc hj nz
    have e := embedded_of_seed_ne_zero ha b hp inc hj nz
    have col : neg (cell S j zero ≐ qzero) :: Γ ⊢[PRAAx] cell (embedding A D d) i j ≐ cell T i zero := by
      refine (matrix_at D (identityInputs D d) d (increasingFillings D d) (embedded A D d)
        hi hj).eqTrans (Prf.eqTrans ?_ (seedAt_at D d _ hi).eqSymm)
      ipra_rw [increasing_filling_at D d i hi,e] using [subst_value]
    have ad := (adjoint_at S k one j zero hj (le_refl one)).eqTrans ((point_congr u).eqTrans point_one)
    exact (qmul_congr col u).eqTrans (qmul_congr (.eqRefl _)
      ((qmul_congr ad u).eqTrans (qmul_one_right _ qone_canonical))).eqSymm

theorem insert_seed_at (ha : Γ ⊢[PRAAx] fillingValid A d)
    (b : Γ ⊢[PRAAx] branches A D d) (hp : Γ ⊢[PRAAx] diagramRowValid A P d)
    (inc : Γ ⊢[PRAAx] increasingFilling A P d) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    Γ ⊢[PRAAx] cell (rightMap (embedding A D d) (seedAt A d P) m k one) i zero ≐
      cell (seedAt D d (extend A D P d)) i zero := by
  intro m k
  let S := seedAt A d P
  let T := seedAt D d (extend A D P d)
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have norm := (right_map_cell (adjoint S k one) S one k one zero zero hz hz).eqSymm.eqTrans
    ((cell_congr (seedAt_gram ha hp inc) (.eqRefl _) (.eqRefl _)).eqTrans
      ((matId_at one zero zero hz hz).eqTrans (delta_equal _ _ (.eqRefl _))))
  have c := canonical_congr (seedAt_at D d (extend A D P d) hi) (product_canonical _ _ _)
  refine (right_map_cell _ _ _ _ _ _ _ hi hz).eqTrans (Prf.eqTrans ?_
    ((qmul_congr (.eqRefl (cell T i zero)) norm).eqTrans (qmul_one_right _ c)))
  refine sum_scale_of ?_
  ipra_enter [hj] with [ha,b,hp,inc,hi] using [S,T,k,subst_embedding,subst_seedAt,subst_extend,
    subst_fillingValid,subst_branches,subst_diagramRowValid,subst_increasingFilling,
    subst_retainedFillingCount,subst_adjoint,subst_cell,subst_scalarData]
  exact ipra_chain [scalar_body_at _ _ _ _ _,insert_seed_term ha b hp inc hi hj,
    qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm]

theorem insert_seed (ha : Γ ⊢[PRAAx] fillingValid A d)
    (b : Γ ⊢[PRAAx] branches A D d) (hp : Γ ⊢[PRAAx] diagramRowValid A P d)
    (inc : Γ ⊢[PRAAx] increasingFilling A P d) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    Γ ⊢[PRAAx] same (rightMap (embedding A D d) (seedAt A d P) m k one)
      (seedAt D d (extend A D P d)) m one := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [ha,b,hp,inc] using [subst_embedding,subst_seedAt,subst_extend,
    subst_fillingValid,subst_branches,subst_diagramRowValid,subst_increasingFilling,
    subst_retainedFillingCount,subst_rightMap]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact insert_seed_at ha b hp inc hi

#print axioms selector_congr
#print axioms embedded_of_seed_ne_zero
#print axioms insert_seed_term
#print axioms insert_seed_at
#print axioms insert_seed

end GaussianFillingBranch

end LeanProofs.IPRA.Analysis
