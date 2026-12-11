import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorShellPanels
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments

/-! The rational harmonic weights on one detector shell have the exact
natural clipped harmonic mass over the common factorial scale. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorPanelMass

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB tail_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalNonnegativePowers (fraction_congr)
open RationalFiniteSum (sum)
open RationalArithmetic (add)
open RationalAlgebra (add_congr positive_product)
open TwistThetaDetectorGrid (clippedStart clippedMass harmonicScale gridEnd harmonic_quotient_exact)
open TwistThetaDetectorShellPanels (offset shellPanels numerator_at_offset offset_step panel_address)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A natural row over one fixed positive denominator. -/
def fractionBody (a : PTm 2) : PTm 2 := fraction (inst2 a (var 0) (fstT (var 1))) (sndT (var 1))

theorem fraction_body_at (a : PTm 2) (i x F : PTm n) :
    Γ ⊢[PRAAx] inst2 (fractionBody a) i (pairT x F) ≐ fraction (inst2 a i x) F := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT x F] (fractionBody a) ≐ fraction (inst2 a i x) F
  simp only [fractionBody, GaussianEuclideanDistanceName.subst_fraction, subst_inst2,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (fraction (inst2 a (var 0) (var 1)) (var 2) : PTm 3)
    with [.eqRefl i, fst_pair x F, snd_pair x F]

theorem fraction_zero (F : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] fraction zero F ≐ RationalIntegerNormalization.integerCode (ZT.natLit 0) := by
  exact RationalIntegerNormalization.normalize_integer _ _ _ hF (by ipra_lc)

theorem add_fraction_same (A B F : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] add (fraction A F) (fraction B F) ≐ fraction (A+B) F := by
  have hFF := positive_product hF hF
  have rep := RationalRepresentations.represents_add (Γ := Γ) _ _ _ _ _ _
    (fraction_represents A F hF) (fraction_represents B F hF)
  exact RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.add_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ hF) rep (fraction_represents _ _ hF) hFF hF
    (by ipra_lc)

private def fractionSumLaw (a : PTm 2) (N x F : PTm n) : Fm PTm n :=
  le one F ⟶ sum (fractionBody a) N (pairT x F) ≐ fraction (ap2 (sumF a) N x) F

ipra_subst fractionSumLaw

theorem sum_fractions (a : PTm 2) (N x F : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] sum (fractionBody a) N (pairT x F) ≐ fraction (ap2 (sumF a) N x) F := by
  suffices law : Γ ⊢[PRAAx] fractionSumLaw a N x F from law.impE hF
  ipra_qfind_at N with (fractionSumLaw a (var 0) (Syn.shift x) (Syn.shift F))
    (by exact ⟨le_QF _ _, trivial⟩) [subst_fractionSumLaw]
  · ipra_enter [positive] using [fractionSumLaw]
    exact (RationalFiniteSum.sum_zero _ _).eqTrans
      ((fraction_congr (LeanProofs.IPRA.sum_zero a x) (.eqRefl F)).eqTrans (fraction_zero F positive)).eqSymm
  · ipra_step [ih] using [subst_fractionSumLaw]
    ipra_enter [positive] with [ih] using [fractionSumLaw]
    let i : PTm (n+1) := var 0
    let y := Syn.shift x
    let D := Syn.shift F
    have acc := ih.impE positive
    let Δ := le one D :: fractionSumLaw a i y D :: Γ.map Fm.shift
    have row := fraction_body_at (Γ := Δ) a i y D
    have next := LeanProofs.IPRA.sum_succ (Γ := Δ) a i y
    exact (RationalFiniteSum.sum_succ _ _ _).eqTrans
      ((add_congr acc row).eqTrans
        ((add_fraction_same _ _ D positive).eqTrans (fraction_congr next.eqSymm (.eqRefl D))))

def harmonicBody : PTm 2 := fractionBody (offB hB)
def harmonicData (K T k g : PTm n) : PTm n :=
  let F := harmonicScale K T
  pairT (pairT (monus (clippedStart K T k g) one) F) F

ipra_subst harmonicData

theorem harmonic_at (K T k g i : PTm n) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hi : Γ ⊢[PRAAx] lt i (shellPanels K T k g)) :
    Γ ⊢[PRAAx] inst2 harmonicBody i (harmonicData K T k g) ≐ fraction one (K+(offset K T k g+i)) := by
  let A := clippedStart K T k g
  let F := harmonicScale K T
  let j := offset K T k g+i
  have origin := numerator_at_offset K T k g hT
  have hA : Γ ⊢[PRAAx] le one A := le_trans hK (le_congr (.eqRefl K) origin (le_add_right K _))
  have read : Γ ⊢[PRAAx] succ (monus A one+i) ≐ K+j := by
    have a := eq_add_of_le hA
    exact (show Γ ⊢[PRAAx] succ (monus A one+i) ≐ (one+monus A one)+i by ipra_ring).eqTrans
      ((congrAdd (a.eqSymm.eqTrans origin.eqSymm) (.eqRefl i)).eqTrans (add_assoc K (offset K T k g) i))
  have num := (tail_at i (monus A one) F).eqTrans (congrAp2 quoF (.eqRefl F) read)
  exact (fraction_body_at (offB hB) i (pairT (monus A one) F) F).eqTrans
    ((fraction_congr num (.eqRefl F)).eqTrans (harmonic_quotient_exact K T j hK hT (panel_address K T k g i hT hi).andE₁))

theorem harmonic_shell_sum (K T k g : PTm n) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] sum harmonicBody (shellPanels K T k g) (harmonicData K T k g) ≐
      fraction (clippedMass K T k (harmonicScale K T) g) (harmonicScale K T) := by
  let F := harmonicScale K T
  let A := clippedStart K T k g
  let B := clippedStart K T k (succ g)
  let L := shellPanels K T k g
  let P := monus A one
  let M := ap2 (sumF (offB hB)) L (pairT P F)
  have hF : Γ ⊢[PRAAx] le one F := Common.one_le_of_pos (fact_pos (gridEnd K T))
  have origin := numerator_at_offset K T k g hT
  have next := numerator_at_offset K T k (succ g) hT
  have hA : Γ ⊢[PRAAx] le one A := le_trans hK (le_congr (.eqRefl K) origin (le_add_right K _))
  have e : Γ ⊢[PRAAx] B ≐ one+(P+L) := by
    have step := offset_step (Γ := Γ) K T k g
    have positive := eq_add_of_le hA
    dsimp only [P,B,L]
    ipra_lc -natEq next+Groth.ι (IPRA.Q.mk Γ one)*natEq step+natEq origin+natEq positive
  have stop : Γ ⊢[PRAAx] monus B one ≐ P+L := Common.monus_of_eq e
  have split : Γ ⊢[PRAAx] S (monus B one) F ≐ S P F+M :=
    (congrAp2 (sumF hB) stop (.eqRefl F)).eqTrans (sum_split hB P L F)
  exact (sum_fractions (offB hB) L (pairT P F) F hF).eqTrans
    (fraction_congr (Common.monus_of_eq split).eqSymm (.eqRefl F))

#print axioms harmonic_at
#print axioms harmonic_shell_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorPanelMass
