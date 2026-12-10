import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitLogDerivScheduled
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitLogDerivModel

/-!
# The node agreement of the contour pole test from the margins of two tables

`SplitLogDerivModel.rootSumClose m z C R ε D` states `|C'(z)/C(z) − Σ_i 1/(z − R_i)| ≤ ε/D` at the
nodes `z(i)`, `i < m`, of a side. This module derives it for a table and the root list of its
split from the data of the table at the nodes:

* `nodeData m z C ρ B M`: at every node, `|z| ≤ ρ`, `|C(z)| ≥ 1/B` and `|C'(z)| ≤ M`.
* `root_sum_close_of_nodes`: for a table `S` whose split pays its coefficient error on the disk of
  radius `ρ + 1` (`errorNumerator S bound (ρ+1) · 2^p ≤ errorDenominator S bound t`), with
  `2·B ≤ 2^p`: `rootSumClose m z S (returnedRoots S bound t) (2·B + M·2·B·B) 2^p`.
* `nonprincipal_root_sum_close`, `principal_root_sum_close`: the scheduled tables
  (`ρ = anchor J`, `p = k + 1`), against `NonprincipalExponentTaylorSplit.roots`,
  `PrincipalTaylorSplit.roots`.
* `pointwise_h_of_nodes`, `pointwise_v_of_nodes`: the hypotheses `pointwiseH`, `pointwiseV` of
  `ContourJoinAgreement.contour_pole_contradiction_pointwise` for the two full root lists
  `returnedRoots Su …`, `returnedRoots St …`, at the error
  `((2·Bu + Mu·2·Bu·Bu) + (2·Bt + Mt·2·Bt·Bt) + εw)/2^p`, from the node data of the two tables
  and the agreement `SplitLogDerivModel.tablesWindow` of the window with the difference of the
  two logarithmic derivatives within `εw/2^p`.

Not proved here (explicit hypotheses): the node data of each table (disk, margin, slope at every
node of the side), the success tags and budgets of the splits, `2·B ≤ 2^p`, and the agreement of
the window with the difference of the logarithmic derivatives of the tables.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitLogDerivNodes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower)
open GaussianTaylorSplitCore (returnedRoots subst_returnedRoots subst_status subst_degree subst_lead)
open GaussianTaylorSplitValueError (errorNumerator errorDenominator)
open GeneratedExponentTables (block count)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorCoefficientProgram (anchor)
open ContourJoinAgreement (pointwiseH pointwiseV)
open SplitLogDerivScheduled (budgeted_log_derivative)
open SplitLogDerivModel (rootSumClose tablesWindow nodeH nodeV pointwise_h pointwise_v)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst errorNumerator [GaussianPositiveRealArithmetic.numerator, RationalSupMetric.numeratorOf,
  ZT.subst]
ipra_subst errorDenominator [RationalSupMetric.denominatorOf]

/-- At the nodes `z(i)`, `i < m`: `|z| ≤ ρ`, `|C(z)| ≥ 1/B` and `|C'(z)| ≤ M`. -/
def nodeData (m : PTm n) (z : PTm (n+1)) (C ρ B M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    (bounded z (Syn.shift ρ) one ⋏
      (lower (evaluate (Syn.shift C) z) one (Syn.shift B) ⋏
        bounded (GaussianRationalHornerDerivative.evaluate (Syn.shift C) z) (Syn.shift M) one)))

/-- **The logarithmic derivative of a table against the root sum of its split at the nodes of a
side**, for a split that pays its coefficient error on the disk of radius `ρ + 1`. -/
theorem root_sum_close_of_nodes (m : PTm n) (z : PTm (n+1)) (S bound t ρ p B M : PTm n)
    (hlen : Γ ⊢[PRAAx] length S ≐ succ bound)
    (hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S bound ≐ one)
    (budget : Γ ⊢[PRAAx] le (errorNumerator S bound (succ ρ)*unit p)
      (one*errorDenominator S bound t))
    (hB : Γ ⊢[PRAAx] le one B) (small : Γ ⊢[PRAAx] le (two*B) (unit p))
    (nodes : Γ ⊢[PRAAx] nodeData m z S ρ B M) :
    Γ ⊢[PRAAx] rootSumClose m z S (returnedRoots S bound t) (two*B+M*(two*B*B)) (unit p) := by
  unfold rootSumClose
  ipra_enter [hi] with [hlen, hs, budget, hB, small] using [subst_length, subst_status,
    subst_errorNumerator, subst_errorDenominator, subst_unit, subst_returnedRoots]
  have here := Prf.impE nodes.allOpen.wk hi
  exact budgeted_log_derivative _ _ _ _ _ _ _ _ hlen hs budget here.andE₁ hB here.andE₂.andE₁
    here.andE₂.andE₂ small

/-- A nonprincipal table against the root list of its split at the nodes of a side. -/
theorem nonprincipal_root_sum_close (m : PTm n) (z : PTm (n+1)) (q b J k B M : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let T := entry (block q) b
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one)
    (hB : Γ ⊢[PRAAx] le one B) (small : Γ ⊢[PRAAx] le (two*B) (unit (succ k)))
    (nodes : let T := entry (block q) b
      Γ ⊢[PRAAx] nodeData m z
        (NonprincipalExponentTaylorSplit.source (sndT T) q (fstT T) J (succ k)) (anchor J) B M) :
    let T := entry (block q) b
    Γ ⊢[PRAAx] rootSumClose m z
      (NonprincipalExponentTaylorSplit.source (sndT T) q (fstT T) J (succ k))
      (NonprincipalExponentTaylorSplit.roots (sndT T) q (fstT T) J k)
      (two*B+M*(two*B*B)) (unit (succ k)) := by
  intro T
  let S := NonprincipalExponentTaylorSplit.source (sndT T) q (fstT T) J (succ k)
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S (horizon q J (succ k)) ≐ one :=
    (GaussianTaylorSplitCore.returned_status S (horizon q J (succ k)) (splitStage q J k)).eqSymm.eqTrans
      hs
  exact root_sum_close_of_nodes m z S (horizon q J (succ k)) (splitStage q J k) (anchor J) (succ k)
    B M (NonprincipalExponentTaylorSplit.source_length _ _ _ _ _) htag
    (RetainedTaylorSplitValueError.scheduled_budget q b J k hq hb hs) hB small nodes

/-- The principal table against the root list of its split at the nodes of a side. -/
theorem principal_root_sum_close (m : PTm n) (z : PTm (n+1)) (q J k B M : PTm n)
    (hs : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J k ≐ one)
    (hB : Γ ⊢[PRAAx] le one B) (small : Γ ⊢[PRAAx] le (two*B) (unit (succ k)))
    (nodes : Γ ⊢[PRAAx] nodeData m z (PrincipalTaylorSplit.source q J (succ k)) (anchor J) B M) :
    Γ ⊢[PRAAx] rootSumClose m z (PrincipalTaylorSplit.source q J (succ k))
      (PrincipalTaylorSplit.roots q J k) (two*B+M*(two*B*B)) (unit (succ k)) := by
  let S := PrincipalTaylorSplit.source q J (succ k)
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S (horizon q J (succ k)) ≐ one :=
    (GaussianTaylorSplitCore.returned_status S (horizon q J (succ k)) (splitStage q J k)).eqSymm.eqTrans
      hs
  exact root_sum_close_of_nodes m z S (horizon q J (succ k)) (splitStage q J k) (anchor J) (succ k)
    B M (PrincipalTaylorSplit.source_length _ _ _) htag
    (PrincipalTaylorSplitValueError.split_budget q J k hs) hB small nodes

/-- **The horizontal node agreement of the contour pole test from the node data of two tables.**
The lists of the model row are the full root lists of the two splits. -/
theorem pointwise_h_of_nodes (J Sm U a b m p Pw εw : PTm n)
    (Su bu tu ρu Bu Mu St bt tt ρt Bt Mt : PTm n)
    (hlenU : Γ ⊢[PRAAx] length Su ≐ succ bu)
    (hsU : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status Su bu ≐ one)
    (budgetU : Γ ⊢[PRAAx] le (errorNumerator Su bu (succ ρu)*unit p)
      (one*errorDenominator Su bu tu))
    (hBu : Γ ⊢[PRAAx] le one Bu) (smallU : Γ ⊢[PRAAx] le (two*Bu) (unit p))
    (nodesU : Γ ⊢[PRAAx] nodeData m (nodeH J Sm U a b) Su ρu Bu Mu)
    (hlenT : Γ ⊢[PRAAx] length St ≐ succ bt)
    (hsT : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status St bt ≐ one)
    (budgetT : Γ ⊢[PRAAx] le (errorNumerator St bt (succ ρt)*unit p)
      (one*errorDenominator St bt tt))
    (hBt : Γ ⊢[PRAAx] le one Bt) (smallT : Γ ⊢[PRAAx] le (two*Bt) (unit p))
    (nodesT : Γ ⊢[PRAAx] nodeData m (nodeH J Sm U a b) St ρt Bt Mt)
    (window : Γ ⊢[PRAAx] tablesWindow m (nodeH J Sm U a b) Su St Pw εw (unit p)) :
    Γ ⊢[PRAAx] pointwiseH J Sm U (returnedRoots Su bu tu) (returnedRoots St bt tt) Pw a b m
      ((two*Bu+Mu*(two*Bu*Bu))+(two*Bt+Mt*(two*Bt*Bt))+εw) (unit p) :=
  pointwise_h J Sm U Su St _ _ Pw a b m _ _ εw (unit p) (unit_positive p)
    (root_sum_close_of_nodes m _ Su bu tu ρu p Bu Mu hlenU hsU budgetU hBu smallU nodesU)
    (root_sum_close_of_nodes m _ St bt tt ρt p Bt Mt hlenT hsT budgetT hBt smallT nodesT) window

/-- **The vertical node agreement of the contour pole test from the node data of two tables.** -/
theorem pointwise_v_of_nodes (J Sm U a b m p Pw εw : PTm n)
    (Su bu tu ρu Bu Mu St bt tt ρt Bt Mt : PTm n)
    (hlenU : Γ ⊢[PRAAx] length Su ≐ succ bu)
    (hsU : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status Su bu ≐ one)
    (budgetU : Γ ⊢[PRAAx] le (errorNumerator Su bu (succ ρu)*unit p)
      (one*errorDenominator Su bu tu))
    (hBu : Γ ⊢[PRAAx] le one Bu) (smallU : Γ ⊢[PRAAx] le (two*Bu) (unit p))
    (nodesU : Γ ⊢[PRAAx] nodeData m (nodeV J Sm U a b) Su ρu Bu Mu)
    (hlenT : Γ ⊢[PRAAx] length St ≐ succ bt)
    (hsT : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status St bt ≐ one)
    (budgetT : Γ ⊢[PRAAx] le (errorNumerator St bt (succ ρt)*unit p)
      (one*errorDenominator St bt tt))
    (hBt : Γ ⊢[PRAAx] le one Bt) (smallT : Γ ⊢[PRAAx] le (two*Bt) (unit p))
    (nodesT : Γ ⊢[PRAAx] nodeData m (nodeV J Sm U a b) St ρt Bt Mt)
    (window : Γ ⊢[PRAAx] tablesWindow m (nodeV J Sm U a b) Su St Pw εw (unit p)) :
    Γ ⊢[PRAAx] pointwiseV J Sm U (returnedRoots Su bu tu) (returnedRoots St bt tt) Pw a b m
      ((two*Bu+Mu*(two*Bu*Bu))+(two*Bt+Mt*(two*Bt*Bt))+εw) (unit p) :=
  pointwise_v J Sm U Su St _ _ Pw a b m _ _ εw (unit p) (unit_positive p)
    (root_sum_close_of_nodes m _ Su bu tu ρu p Bu Mu hlenU hsU budgetU hBu smallU nodesU)
    (root_sum_close_of_nodes m _ St bt tt ρt p Bt Mt hlenT hsT budgetT hBt smallT nodesT) window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitLogDerivNodes
