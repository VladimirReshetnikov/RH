import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartDictionaryGerms
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling

/-!
# A germ minus a signed head: the table `G − Hp + Hm`

For three coefficient tables `G`, `Hp`, `Hm` of length `d+1`,

  `headedTable G Hp Hm d = G + (Hm + (−1)·Hp)`

(coefficientwise: `ChartDictionaryGerms.sumTable` and
`GaussianRationalCoefficientScaling.scaled` with the scalar `qnegative qone`). `Hp` and `Hm` are meant
to be the two nonnegative halves of a signed exponential sum `Hd = Hp − Hm` (the head of the window,
`HeadGermStage`), so that the table is a germ of `G − Hd`.

Proved here, for arbitrary terms:

* `headed_length`, `headed_canonical`: length `d+1` and canonical coefficients, with no hypothesis;
* `headed_evaluation`: `(G − Hp + Hm)(z) = G(z) − (Hp(z) − Hm(z))`;
* `negated_cap`, `negated_overlap`: a cap and a change of centre pass to the negated table with the
  same constants;
* `headed_cap`: `|G| ≤ Ag/D`, `|Hp| ≤ Ap/D`, `|Hm| ≤ Am/D` on a disk give
  `|G − Hp + Hm| ≤ (Ag + (Am + Ap))/D` there;
* `headed_overlap`: the changes of centre of `G` with error `2^-(e+1)` and of `Hp`, `Hm` with error
  `2^-(e+2)` give the change of centre of the headed table with error `2^-e`
  (`ChartDictionaryGerms.sum_overlap` twice);
* `overlap_precision`: transport of `chartOverlap` along an equality of the precision.

Not proved here: nothing is assumed beyond the displayed lengths, caps and overlaps.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermFactor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalCoefficientScaling (scaled subst_scaled scaled_length evaluation_linearity)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (evaluate qadd qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative subst_qnegative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qone subst_qone)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open FinitePolePilotTransfer (chartOverlap overlap_at subst_chartOverlap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open ChartDictionaryGerms (sumTable subst_sumTable sum_length sum_canonical sum_evaluation sum_disk_cap sum_overlap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Algebra at one point -/

private theorem headed_value (g m p : PTm n) :
    Γ ⊢[PRAAx] qadd g (qadd m (qmul (qnegative qone) p)) ≐ qsub g (qsub p m) := by ipra_gauss_eq

private theorem neg_value (x : PTm n) : Γ ⊢[PRAAx] qsub qzero x ≐ qmul (qnegative qone) x := by ipra_gauss_eq

private theorem neg_difference (a b : PTm n) :
    Γ ⊢[PRAAx] qsub b a ≐ qsub (qmul (qnegative qone) a) (qmul (qnegative qone) b) := by ipra_gauss_eq

/-! ### The negated table -/

theorem negated_length (H d : PTm n) (h : Γ ⊢[PRAAx] length H ≐ succ d) :
    Γ ⊢[PRAAx] length (scaled H (qnegative qone)) ≐ succ d :=
  (scaled_length _ _).eqTrans h

/-- A cap passes to the negated table. -/
theorem negated_cap (H R S A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) (cap : Γ ⊢[PRAAx] diskCap H R S A D) :
    Γ ⊢[PRAAx] diskCap (scaled H (qnegative qone)) R S A D := by
  unfold diskCap
  ipra_enter [hw] with [hD, cap] using [subst_scaled, subst_qnegative, subst_qone, subst_diskCap]
  exact bound_congr ((neg_value _).eqTrans (evaluation_linearity _ _ (var 0)).eqSymm) (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ hD
      (MetricTactics.distance_zero_of_bounded hD (disk_cap_at _ _ _ _ _ (var 0) cap hw)))

/-- A change of centre passes to the negated tables. -/
theorem negated_overlap (New Old e : PTm n) (h : Γ ⊢[PRAAx] chartOverlap New Old e) :
    Γ ⊢[PRAAx] chartOverlap (scaled New (qnegative qone)) (scaled Old (qnegative qone)) e := by
  unfold chartOverlap
  ipra_enter [hv] with [h] using [subst_scaled, subst_qnegative, subst_qone, subst_chartOverlap]
  have d := overlap_at _ _ _ (var 0) h hv
  exact distance_congr (evaluation_linearity _ _ _).eqSymm (evaluation_linearity _ _ _).eqSymm (.eqRefl _)
    (.eqRefl _)
    (bound_congr (neg_difference _ _) (.eqRefl _) (.eqRefl _) (distance_symmetric _ _ _ _ (unit_positive _) d))

/-- Transport of a change of centre along an equality of the precision. -/
theorem overlap_precision (New Old e e' : PTm n) (h : Γ ⊢[PRAAx] e' ≐ e)
    (hc : Γ ⊢[PRAAx] chartOverlap New Old e) : Γ ⊢[PRAAx] chartOverlap New Old e' := by
  ipra_rw [h] using [subst_chartOverlap]
  exact hc

/-! ### The headed table -/

/-- **The table `G − Hp + Hm`** of length `d+1`. -/
def headedTable (G Hp Hm d : PTm n) : PTm n :=
  sumTable G (sumTable Hm (scaled Hp (qnegative qone)) d) d
ipra_subst headedTable [subst_sumTable, subst_scaled, subst_qnegative, subst_qone]

theorem headed_length (G Hp Hm d : PTm n) : Γ ⊢[PRAAx] length (headedTable G Hp Hm d) ≐ succ d :=
  sum_length _ _ _

theorem headed_canonical (G Hp Hm d J : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (headedTable G Hp Hm d) d J :=
  sum_canonical _ _ _ _

/-- **The value of the headed table**: `G(z) − (Hp(z) − Hm(z))`. -/
theorem headed_evaluation (G Hp Hm d z : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (hHp : Γ ⊢[PRAAx] length Hp ≐ succ d) (hHm : Γ ⊢[PRAAx] length Hm ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (headedTable G Hp Hm d) z ≐
      qsub (evaluate G z) (qsub (evaluate Hp z) (evaluate Hm z)) :=
  (sum_evaluation G _ d z hG (sum_length _ _ _)).eqTrans
    ((qadd_congr (.eqRefl _)
      ((sum_evaluation Hm _ d z hHm (negated_length Hp d hHp)).eqTrans
        (qadd_congr (.eqRefl _) (evaluation_linearity Hp _ z)))).eqTrans (headed_value _ _ _))

/-- **The cap of the headed table.** -/
theorem headed_cap (G Hp Hm d R S Ag Ap Am D : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (hHp : Γ ⊢[PRAAx] length Hp ≐ succ d) (hHm : Γ ⊢[PRAAx] length Hm ≐ succ d)
    (hD : Γ ⊢[PRAAx] le one D)
    (capG : Γ ⊢[PRAAx] diskCap G R S Ag D) (capP : Γ ⊢[PRAAx] diskCap Hp R S Ap D)
    (capM : Γ ⊢[PRAAx] diskCap Hm R S Am D) :
    Γ ⊢[PRAAx] diskCap (headedTable G Hp Hm d) R S (Ag+(Am+Ap)) D :=
  sum_disk_cap G _ d R S Ag (Am+Ap) D hG (sum_length _ _ _) hD capG
    (sum_disk_cap Hm _ d R S Am Ap D hHm (negated_length Hp d hHp) hD capM (negated_cap Hp R S Ap D hD capP))

/-- **The change of centre of the headed table** with error `2^-e`, from that of `G` with error
`2^-(e+1)` and those of the two halves with error `2^-(e+2)`. -/
theorem headed_overlap (G' Hp' Hm' d' G Hp Hm d e : PTm n)
    (hG' : Γ ⊢[PRAAx] length G' ≐ succ d') (hHp' : Γ ⊢[PRAAx] length Hp' ≐ succ d')
    (hHm' : Γ ⊢[PRAAx] length Hm' ≐ succ d')
    (hG : Γ ⊢[PRAAx] length G ≐ succ d) (hHp : Γ ⊢[PRAAx] length Hp ≐ succ d)
    (hHm : Γ ⊢[PRAAx] length Hm ≐ succ d)
    (ovG : Γ ⊢[PRAAx] chartOverlap G' G (succ e))
    (ovP : Γ ⊢[PRAAx] chartOverlap Hp' Hp (succ (succ e)))
    (ovM : Γ ⊢[PRAAx] chartOverlap Hm' Hm (succ (succ e))) :
    Γ ⊢[PRAAx] chartOverlap (headedTable G' Hp' Hm' d') (headedTable G Hp Hm d) e :=
  sum_overlap G' _ d' G _ d e hG' (sum_length _ _ _) hG (sum_length _ _ _) ovG
    (sum_overlap Hm' _ d' Hm _ d (succ e) hHm' (negated_length Hp' d' hHp') hHm (negated_length Hp d hHp)
      ovM (negated_overlap _ _ _ ovP))

#print axioms headed_evaluation
#print axioms headed_cap
#print axioms headed_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermFactor
