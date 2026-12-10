import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightConcat
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitLogDerivModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistModel
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.Polynomials.Translation.GaussianInverseBinomialRows

/-!
# The character sums of logarithmic derivatives against concatenated root lists

The twisted Mellin identity on the Taylor tables (`DecayGridConcrete.mellin_against_twisted_concrete`)
has on its right side the two sums

* `characterSum q J k' z = Σ_{o < count q} −C_o'/C_o(z)` (`PrimeWindowTowerCharactersSum`), over the
  nonprincipal ordinals of level `q`, and
* `twistedCharacterSum q d J k' z = Σ_{o ≤ count q} −C_{e_o}'/C_{e_o}(z)` (`MellinTwistModel`), over the
  twists `e_o = entry (table q d) o` at level `q·d`,

where `C_o` is the scheduled Taylor table of the ordinal `o` at the stage `k'`. The split of the
table at the stage `k' = k + 1` returns a root list (`NonprincipalExponentTaylorSplit.roots … J k`).
Terms of this module:

* `ownTable q o J k`, `ownRoots q o J k`: the table `source (sndT T) q (fstT T) J (k+1)` and the
  root list `roots (sndT T) q (fstT T) J k` of the ordinal `o` of level `q`, `T = entry (block q) o`:
  exactly the terms `C`, `R` of `SplitLogDerivScheduled.nonprincipal_log_derivative` and
  `TubeMarksRightStrip.right_strip_log_derivative`;
* `untwistedRoots q J k`: the concatenation of `ownRoots q o J k` over `o < count q`;
* `twistedRoots q d J k`: the concatenation of `ownRoots (q·d) e_o J k` over `o ≤ count q`.

Results (arbitrary terms, arbitrary context):

* `log_sum_against_fold`: for a body `f` and a family of lists: if at every index `o < N` the value
  `f_o` is within `ε/D` of minus the root sum of the block `o`, then `Σ_{o<N} f_o` is within `N·ε/D`
  of minus the root sum of the concatenated list (`FarRightConcat.root_sum_fold`);
* `table_log_derivative`: `logDerivative q o J (k+1) z ≐ −(C'(z)/C(z))` for `C = ownTable q o J k`
  (the table of the Mellin identity at the stage `k + 1` is literally the table that is split);
* `character_sum_against_roots`: if for every ordinal `o < count q`
  `|C_o'(z)/C_o(z) − Σ_i 1/(z − R_{o,i})| ≤ ε/D` (`C_o = ownTable q o J k`, `R_o = ownRoots q o J k`),
  then `characterSum q J (k+1) z` is within `count q·ε/D` of minus the root sum of
  `untwistedRoots q J k`;
* `twisted_sum_against_roots`: the same for `twistedCharacterSum q d J (k+1) z` and
  `twistedRoots q d J k`, with `(count q + 1)·ε/D`.

Not proved here: the distance at each ordinal is a hypothesis, given as a function of the ordinal
term `o` in the context extended by `o < count q` (resp. `o < count q + 1`); it is applied at one
computed ordinal (`PrimeWindowTowerCharactersPointwise.counterexample`). Nothing is said about the
principal table.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightSums

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length fold entry_congr)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMatrixFiniteSums (negativeBody negative_body_at sum_negative)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianNamedDifference (negative_distance)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalRootLogDerivative (rootSum)
open GeneratedExponentTables (count)
open PrimeRemainderTwistOrdinal (table)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)
open PrimeWindowTowerCharactersSum (logDerivative characterSum quotientBody quotientData
  quotient_body_at)
open MellinTwistColumns (modelData)
open MellinTwistModel (twistBody twistedCharacterSum twist_at)
open SplitLogDerivModel (logValue)
open FarRightConcat (root_sum_congr blockSumBody blockData block_sum_at root_sum_fold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### A sum against a concatenated family -/

private theorem negative_term (t : PTm 2) (i x a b ε D : PTm n)
    (hb : Γ ⊢[PRAAx] inst2 t i x ≐ b)
    (h : Γ ⊢[PRAAx] distanceBounded a (qnegative b) ε D) :
    Γ ⊢[PRAAx] distanceBounded a (inst2 (negativeBody t) i x) ε D := by
  rw [negative_body_at]
  exact distance_congr (.eqRefl _) (negative_congr hb.eqSymm) (.eqRefl _) (.eqRefl _) h

/-- **A sum of values against the root sum of a concatenated family.** -/
theorem log_sum_against_fold (f : PTm 2) (inner : PR 2) (yf outer x z N ε D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (h : ∀ o : PTm n, (lt o N :: Γ) ⊢[PRAAx] distanceBounded (inst2 f o yf)
      (qnegative (rootSum (Foundations.SequenceComposition.block inner outer x o)
        (length (Foundations.SequenceComposition.block inner outer x o)) z)) ε D) :
    Γ ⊢[PRAAx] distanceBounded (sum f N yf)
      (qnegative (rootSum (fold inner outer x N) (length (fold inner outer x N)) z)) (N*ε) D :=
  distance_congr (.eqRefl _)
    ((sum_negative (blockSumBody inner) N (blockData outer x z)).eqTrans
      (negative_congr (root_sum_fold inner outer x z N).eqSymm))
    (.eqRefl _) (.eqRefl _)
    (sum_distance_of_counterexample f (negativeBody (blockSumBody inner)) N yf (blockData outer x z)
      ε D hD
      (negative_term _ _ _ _ _ _ _ (block_sum_at inner outer x z _) (h _)))

/-! ### The table and the root list of one ordinal -/

/-- The scheduled Taylor table of the ordinal `o` of level `q` at the stage `k + 1`: the table that
the split of stage `k` factors. -/
def ownTable (q o J k : PTm n) : PTm n :=
  NonprincipalExponentTaylorSplit.source (sndT (entry (GeneratedExponentTables.block q) o)) q
    (fstT (entry (GeneratedExponentTables.block q) o)) J (succ k)

/-- The root list of the split of `ownTable q o J k`. -/
def ownRoots (q o J k : PTm n) : PTm n :=
  NonprincipalExponentTaylorSplit.roots (sndT (entry (GeneratedExponentTables.block q) o)) q
    (fstT (entry (GeneratedExponentTables.block q) o)) J k

ipra_subst ownRoots [NonprincipalExponentTaylorSplit.subst_roots,
  GeneratedExponentTables.subst_block]

theorem own_roots_congr {q q' o o' J J' k k' : PTm n} (hq : Γ ⊢[PRAAx] q ≐ q')
    (ho : Γ ⊢[PRAAx] o ≐ o') (hJ : Γ ⊢[PRAAx] J ≐ J') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] ownRoots q o J k ≐ ownRoots q' o' J' k' := by
  ipra_congr (ownRoots (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hq, ho, hJ, hk]
    using [subst_ownRoots]

/-- **The table of the Mellin identity is the table of the split.** -/
theorem table_log_derivative (q o J k z : PTm n) :
    Γ ⊢[PRAAx] logDerivative q o J (succ k) z ≐ qnegative (logValue (ownTable q o J k) z) :=
  (negative_product (GaussianRationalHornerDerivative.evaluate (ownTable q o J k) z)
    (reciprocal (evaluate (ownTable q o J k) z))).eqSymm

/-- One ordinal: minus the logarithmic derivative of the table against minus the root sum of a list
equal to the root list of its split. -/
theorem ordinal_distance (q o J k z R ε D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] R ≐ ownRoots q o J k)
    (h : Γ ⊢[PRAAx] distanceBounded (logValue (ownTable q o J k) z)
      (rootSum (ownRoots q o J k) (length (ownRoots q o J k)) z) ε D) :
    Γ ⊢[PRAAx] distanceBounded (logDerivative q o J (succ k) z)
      (qnegative (rootSum R (length R) z)) ε D :=
  distance_congr (table_log_derivative q o J k z).eqSymm
    (negative_congr (root_sum_congr hR.eqSymm (congrFst hR.eqSymm) (.eqRefl z)))
    (.eqRefl _) (.eqRefl _) (negative_distance _ _ _ _ hD h)

/-! ### The two families of root lists -/

/-- The datum `(Q, (J, k))` of the root programs: level, chart, stage. -/
def levelData (Q J k : PTm n) : PTm n := pairT Q (pairT J k)

ipra_subst levelData

/-- The root list of the ordinal `o` at the level, chart and stage packed in `y`. -/
def rootsAt (o y : PTm n) : PTm n := ownRoots (fstT y) o (fstT (sndT y)) (sndT (sndT y))

ipra_subst rootsAt

/-- The program of `rootsAt`. -/
def rootsF : PR 2 := PTm.toPR (rootsAt (var 0) (var 1) : PTm 2)

theorem roots_program (o Q J k : PTm n) :
    Γ ⊢[PRAAx] ap2 rootsF o (levelData Q J k) ≐ ownRoots Q o J k := by
  let y := levelData Q J k
  have run : Γ ⊢[PRAAx] ap2 rootsF o y ≐ rootsAt o y := by
    simpa only [rootsF, ap2, subst_rootsAt, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using toPR_eq (Γ := Γ) (rootsAt (var 0) (var 1) : PTm 2) ![o, y]
  have r : Γ ⊢[PRAAx] sndT y ≐ pairT J k := snd_pair _ _
  exact run.eqTrans (own_roots_congr (fst_pair _ _) (.eqRefl o)
    ((congrFst r).eqTrans (fst_pair _ _)) ((congrSnd r).eqTrans (snd_pair _ _)))

/-- The sequence `0, 1, …, N − 1` of ordinals. -/
def ordinals (N : PTm n) : PTm n :=
  Foundations.MasterCertificate.sequence (var 0 : PTm 2) N zero

theorem ordinal_at (N o : PTm n) (ho : Γ ⊢[PRAAx] lt o N) :
    Γ ⊢[PRAAx] entry (ordinals N) o ≐ o := by
  simpa only [ordinals, inst2, Syn.subst_var, Matrix.cons_val_zero] using
    Foundations.MasterCertificate.sequence_decode (Γ := Γ) (var 0 : PTm 2) (x := zero) ho

/-- **The untwisted root list** (nonprincipal part): the concatenation over the ordinals
`o < count q` of the root lists of the splits of stage `k` of the tables of level `q`. -/
def untwistedRoots (q J k : PTm n) : PTm n :=
  fold rootsF (ordinals (count q)) (levelData q J k) (count q)

/-- **The twisted root list**: the concatenation over `o ≤ count q` of the root lists of the splits
of stage `k` of the tables of the twists `e_o = entry (table q d) o` at level `q·d`. -/
def twistedRoots (q d J k : PTm n) : PTm n :=
  fold rootsF (table q d) (levelData (q*d) J k) (succ (count q))

theorem untwisted_block (q J k o : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] Foundations.SequenceComposition.block rootsF (ordinals (count q)) (levelData q J k) o ≐
      ownRoots q o J k :=
  (congrAp2 rootsF (ordinal_at (count q) o ho) (.eqRefl _)).eqTrans (roots_program o q J k)

theorem twisted_block (q d J k o : PTm n) :
    Γ ⊢[PRAAx] Foundations.SequenceComposition.block rootsF (table q d) (levelData (q*d) J k) o ≐
      ownRoots (q*d) (entry (table q d) o) J k :=
  roots_program (entry (table q d) o) (q*d) J k

/-! ### The two character sums -/

/-- **The nonprincipal untwisted sum against the untwisted root list.** -/
theorem character_sum_against_roots (q J k z ε D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : ∀ o : PTm n, (lt o (count q) :: Γ) ⊢[PRAAx] distanceBounded
      (logValue (ownTable q o J k) z)
      (rootSum (ownRoots q o J k) (length (ownRoots q o J k)) z) ε D) :
    Γ ⊢[PRAAx] distanceBounded (characterSum q J (succ k) z)
      (qnegative (rootSum (untwistedRoots q J k) (length (untwistedRoots q J k)) z))
      (count q*ε) D :=
  log_sum_against_fold quotientBody rootsF (quotientData q J (succ k) z) (ordinals (count q))
    (levelData q J k) z (count q) ε D hD (fun o =>
      distance_congr (quotient_body_at o q J (succ k) z).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (ordinal_distance q o J k z _ ε D hD.wk (untwisted_block q J k o Prf.hyp0) (h o)))

/-- **The twisted sum against the twisted root list.** -/
theorem twisted_sum_against_roots (q d J k z ε D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : ∀ o : PTm n, (lt o (succ (count q)) :: Γ) ⊢[PRAAx] distanceBounded
      (logValue (ownTable (q*d) (entry (table q d) o) J k) z)
      (rootSum (ownRoots (q*d) (entry (table q d) o) J k)
        (length (ownRoots (q*d) (entry (table q d) o) J k)) z) ε D) :
    Γ ⊢[PRAAx] distanceBounded (twistedCharacterSum q d J (succ k) z)
      (qnegative (rootSum (twistedRoots q d J k) (length (twistedRoots q d J k)) z))
      (succ (count q)*ε) D :=
  log_sum_against_fold twistBody rootsF (modelData q d J (succ k) z) (table q d)
    (levelData (q*d) J k) z (succ (count q)) ε D hD (fun o =>
      distance_congr (twist_at o q d J (succ k) z).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (ordinal_distance (q*d) (entry (table q d) o) J k z _ ε D hD.wk
          (twisted_block q d J k o) (h o)))

#print axioms log_sum_against_fold
#print axioms character_sum_against_roots
#print axioms twisted_sum_against_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightSums
