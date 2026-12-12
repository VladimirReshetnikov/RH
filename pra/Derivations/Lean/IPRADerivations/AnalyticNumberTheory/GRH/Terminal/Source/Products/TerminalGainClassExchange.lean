import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPlaceAggregate
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainClassBalance
import IPRADerivations.Core.EvalTactics

/-! Exchange the original class-one place fold with its dense Mangoldt fold. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassExchange

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainClassBalance (term subst_term data subst_data)
open TerminalGainPlaceFold (parameters subst_parameters dense_at)
open TerminalGainPlaceAggregate (densePlaceBody dense_place_at placeValue placeMask orderAt)
open private subst_placeMask subst_orderAt from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPlaceAggregate

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def readTerm (s : SourceData) (τ j y : PTm n) :=
  term (scalarAt s.twist y) (scalarAt s.modulus y) (scalarAt s.conductor y) j
    (scalarAt s.places y) (scalarAt s.near y) (scalarAt s.far y) (scalarAt s.base y) τ

ipra_subst readTerm [subst_scalarAt,subst_term]

private def readData (s : SourceData) (j y : PTm n) :=
  data (scalarAt s.twist y) (scalarAt s.modulus y) (scalarAt s.conductor y) j
    (scalarAt s.places y) (scalarAt s.near y) (scalarAt s.far y) (scalarAt s.base y)

ipra_subst readData [subst_scalarAt,subst_data]

private theorem subst_Lam {m : ℕ} (σ : Fin n → PTm m) (h : PTm 2) (j z : PTm n) :
    Syn.subst σ (Lam h j z) = Lam h (Syn.subst σ j) (Syn.subst σ z) := by
  simp only [Lam,subst_ap2,subst_pairT,PTm.subst_succ]

private def matrix (s : SourceData) (h : PTm 2) : PTm 3 :=
  readTerm s (var 0) (var 1) (fstT (var 2))*Lam h (var 1) (sndT (var 2))

private theorem matrix_at_pair (s : SourceData) (h : PTm 2) (τ j y z : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix s h) τ j (pairT y z) ≐ readTerm s τ j y*Lam h j z := by
  change Γ ⊢[PRAAx] (Syn.subst ![τ,j,pairT y z] (matrix s h)) ≐ _
  simp only [matrix,PTm.subst_mul,subst_readTerm,subst_Lam,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  refine congrMul ?_ ?_
  · ipra_congr (readTerm s (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl τ,.eqRefl j,fst_pair y z] using [subst_readTerm]
  · apply congrAp2 _ (.eqRefl _)
    exact congrPairT (.eqRefl _) (snd_pair y z)

private theorem weighted_at (s : SourceData) (h : PTm 2) (τ j y z : PTm n) :
    let N := scalarAt s.far y
    let a := pairT (parameters (scalarAt s.twist y) (scalarAt s.conductor y) (scalarAt s.places y)
      (scalarAt s.near y) N (scalarAt s.base y) (orderAt true s τ y) τ) z
    Γ ⊢[PRAAx] placeMask true s τ y*
      inst2 (TerminalGainMangoldtFold.denseWeighted TerminalGainPlaceFold.denseBody h) j a ≐
      readTerm s τ j y*Lam h j z := by
  intro N a
  change Γ ⊢[PRAAx] placeMask true s τ y*Syn.subst ![j,a]
    (inst2 TerminalGainPlaceFold.denseBody (var 0) (fstT (var 1))*Lam h (var 0) (sndT (var 1))) ≐ _
  simp only [PTm.subst_mul,subst_inst2,subst_Lam,Syn.subst_var,subst_fstT,subst_sndT,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have dense := (congrInst2 (Γ := Γ) TerminalGainPlaceFold.denseBody (.eqRefl j) (fst_pair _ z)).eqTrans
    (dense_at (scalarAt s.twist y) (scalarAt s.conductor y) (scalarAt s.places y)
      (scalarAt s.near y) N (scalarAt s.base y) (orderAt true s τ y) τ j)
  have weight : Γ ⊢[PRAAx] Lam h j (sndT a) ≐ Lam h j z :=
    congrAp2 _ (.eqRefl _) (congrPairT (.eqRefl _) (snd_pair _ z))
  ipra_rw [dense,weight]
  let q := scalarAt s.modulus y
  let Q := scalarAt s.conductor y
  let C := TerminalOriginalPrimeGainSum.unitMask Q τ*TerminalOriginalPrimeGainSum.classOneMask q τ
  let X := scalarAt s.near y
  let B := scalarAt s.base y
  let T := TerminalGainPlaceArithmetic.denseTerm (scalarAt s.twist y) Q (scalarAt s.places y)
    X N B (X*B) τ j
  change Γ ⊢[PRAAx] C*(T*Lam h j z) ≐ (C*T)*Lam h j z
  exact (mul_assoc _ _ _).eqSymm

private theorem row_at (s : SourceData) (h : PTm 2) (τ y z : PTm n) :
    let N := scalarAt s.far y
    Γ ⊢[PRAAx] inst2 (oB (matrix s h)) τ (pairT N (pairT y z)) ≐
      inst2 (densePlaceBody true s h) τ (pairT y z) := by
  intro N
  have row := oB_at (Γ := Γ) (matrix s h) τ N (pairT y z)
  refine row.eqTrans (?_ : Γ ⊢[PRAAx] _ ≐ _)
  refine Prf.eqTrans ?_ (dense_place_at true s h τ y z).eqSymm
  unfold placeValue TerminalGainPlaceColumn.value
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [_inside] using [N,subst_scalarAt,subst_placeMask,subst_orderAt,subst_parameters]
  let sh (v : PTm n) := Syn.shift v
  let j : PTm (n+1) := var 0
  rw [inst2_rowB]
  exact (congrInst3 (matrix s h) (fst_pair (sh τ) (pairT (sh y) (sh z))) (.eqRefl j)
    (snd_pair (sh τ) (pairT (sh y) (sh z)))).eqTrans
    ((matrix_at_pair s h (sh τ) j (sh y) (sh z)).eqTrans (weighted_at s h (sh τ) j (sh y) (sh z)).eqSymm)

def columnValue (s : SourceData) (h : PTm 2) (j y z : PTm n) :=
  Lam h j z*ap2 (sumF TerminalGainClassBalance.body) (scalarAt s.conductor y) (readData s j y)

ipra_subst columnValue [subst_Lam,subst_ap2,subst_scalarAt,subst_readData]

def body (s : SourceData) (h : PTm 2) : PTm 2 :=
  columnValue s h (var 0) (fstT (var 1)) (sndT (var 1))

theorem body_at (s : SourceData) (h : PTm 2) (j y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (body s h) j (pairT y z) ≐ columnValue s h j y z := by
  simp only [body,inst2,subst_columnValue,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (columnValue s h (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl j,fst_pair y z,snd_pair y z] using [subst_columnValue]

private theorem col_at (s : SourceData) (h : PTm 2) (j y z : PTm n) :
    let Q := scalarAt s.conductor y
    Γ ⊢[PRAAx] inst2 (pB (matrix s h)) j (pairT Q (pairT y z)) ≐ inst2 (body s h) j (pairT y z) := by
  intro Q
  refine (pB_at (matrix s h) j Q (pairT y z)).eqTrans ?_
  refine Prf.eqTrans ?_ (body_at s h j y z).eqSymm
  unfold columnValue
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [_inside] using [Q,subst_scalarAt,subst_readData,subst_Lam]
  let sh (v : PTm n) := Syn.shift v
  let τ : PTm (n+1) := var 0
  rw [inst2_colB]
  refine (congrInst3 (matrix s h) (.eqRefl τ) (fst_pair (sh j) (pairT (sh y) (sh z)))
    (snd_pair (sh j) (pairT (sh y) (sh z)))).eqTrans ?_
  refine (matrix_at_pair s h τ (sh j) (sh y) (sh z)).eqTrans ?_
  refine Prf.eqTrans (mul_comm _ _) (congrMul (.eqRefl _) ?_)
  exact (TerminalGainClassBalance.body_at _ _ _ _ _ _ _ _ τ).eqSymm

theorem exchange (s : SourceData) (h : PTm 2) (y z : PTm n) :
    let Q := scalarAt s.conductor y
    let N := scalarAt s.far y
    Γ ⊢[PRAAx] ap2 (sumF (densePlaceBody true s h)) Q (pairT y z) ≐
      ap2 (sumF (body s h)) N (pairT y z) := by
  intro Q N
  refine Prf.eqTrans ?_ ((fubini (matrix s h) Q N (pairT y z)).eqTrans ?_)
  · ipra_sum_congr [_inside] using [Q,N,subst_scalarAt]
    exact (row_at s h (var 0) (Syn.shift y) (Syn.shift z)).eqSymm
  · ipra_sum_congr [_inside] using [Q,N,subst_scalarAt]
    exact col_at s h (var 0) (Syn.shift y) (Syn.shift z)

#print axioms exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassExchange
