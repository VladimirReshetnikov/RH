import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumn
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAxisHead

/-! Read an original real-axis weighted row from its residue or from
one explicit common divisor of its index and the character modulus. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwoResidueCharacterRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one eq_one_of_coprime_dvd coprime_dvd_left)
open GeneratedExponentTables (count block)
open ChangedLevelCharacterSamples (sample)
open NonprincipalExponentCoefficient (valueRow subst_valueRow)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qzero qmul ofGaussian_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open ChangedLevelPrimePrefix (prefixData source_row)
open CorrectedCharacterWeightedTail (body)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem periodic (q o c N r : PTm n) (h : Γ ⊢[PRAAx] rem N q ≐ rem r q) :
    Γ ⊢[PRAAx] sample q o c N ≐ sample q o c r := by
  let T := entry (block q) o
  change Γ ⊢[PRAAx] valueRow (sndT T) (fstT T) c (rem N q) ≐ valueRow (sndT T) (fstT T) c (rem r q)
  ipra_congr (valueRow (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl (sndT T),.eqRefl (fstT T),.eqRefl c,h] using [subst_valueRow]

theorem same_residue {q i r M : PTm n} (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] i ≐ q*M+r) (hr : Γ ⊢[PRAAx] lt r q) : Γ ⊢[PRAAx] rem i q ≐ rem r q :=
  (div_mod_unique_at (Common.pos_of_one_le hq) h hr).andE₂.eqTrans
    (div_mod_unique_at (q := zero) (Common.pos_of_one_le hq) (by ipra_ring) hr).andE₂.eqSymm

private theorem weight_congr (K a b : PTm n) {i N : PTm n} (h : Γ ⊢[PRAAx] i ≐ N) :
    Γ ⊢[PRAAx] rootWeight K a b i ≐ rootWeight K a b N := by
  ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl K,.eqRefl a,.eqRefl b,h] using [subst_rootWeight]

private theorem read (q o c K p a b tp tn den j N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one den) (height : Γ ⊢[PRAAx] tp ≐ tn)
    (hN : Γ ⊢[PRAAx] succ j ≐ N) :
    Γ ⊢[PRAAx] inst2 body j (prefixData q o c K p a b tp tn den) ≐
      qmul (sample q o c (succ j)) (radiusPoint (rootWeight K a b N) (unit K)) :=
  (source_row _ _ _ _ _ _ _ _ _ _ _ (Common.pos_of_one_le hq)).eqTrans
    (qmul_congr (.eqRefl _) ((PrincipalRealAxisHead.real_weight K p a b tp tn den (succ j) hd height).eqTrans
      (radius_congr (weight_congr K a b hN) (.eqRefl _))))

theorem identity (q o c K p a b tp tn den M j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] le one den) (height : Γ ⊢[PRAAx] tp ≐ tn)
    (hj : Γ ⊢[PRAAx] succ j ≐ M*q+one) :
    Γ ⊢[PRAAx] inst2 body j (prefixData q o c K p a b tp tn den) ≐ radiusPoint (rootWeight K a b (M*q+one)) (unit K) := by
  have pos := le_trans Common.one_le_two hq
  have res := same_residue pos (hj.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))) hq
  have visible := RetainedCharacterColumn.sample_at_identity_residue q o c (succ j) (Common.pos_of_one_le pos) ho res
  exact (read q o c K p a b tp tn den j _ pos hd height hj).eqTrans ((qmul_congr visible (.eqRefl _)).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right _ (ofGaussian_canonical _ _ (unit_positive K)))))

theorem second (q r o c K p a b tp tn den M j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r q)
    (hd : Γ ⊢[PRAAx] le one den) (height : Γ ⊢[PRAAx] tp ≐ tn)
    (hj : Γ ⊢[PRAAx] succ j ≐ M*q+r) :
    Γ ⊢[PRAAx] inst2 body j (prefixData q o c K p a b tp tn den) ≐
      qmul (sample q o c r) (radiusPoint (rootWeight K a b (M*q+r)) (unit K)) := by
  have res := same_residue hq (hj.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))) hr
  exact (read q o c K p a b tp tn den j _ hq hd height hj).eqTrans (qmul_congr (periodic q o c (succ j) r res) (.eqRefl _))

/-- Arbitrary common factors, including composite factors, mask the literal row. -/
theorem zero_of_factor (q d o c K p a b tp tn den j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le two d) (ho : Γ ⊢[PRAAx] lt o (count q))
    (divq : Γ ⊢[PRAAx] dvd d q) (divj : Γ ⊢[PRAAx] dvd d (succ j)) :
    Γ ⊢[PRAAx] inst2 body j (prefixData q o c K p a b tp tn den) ≐ qzero := by
  have hdp := Common.pos_of_one_le (le_trans Common.one_le_two hd)
  have unit : Γ ⊢[PRAAx] neg (gcd (succ j) q ≐ one) := by
    refine .impI ?_
    have h : (gcd (succ j) q ≐ one) :: Γ ⊢[PRAAx] gcd q (succ j) ≐ one := gcd_comm_one (Common.pos_of_one_le hq).wk Prf.hyp0
    have one := eq_one_of_coprime_dvd hdp.wk (coprime_dvd_left hdp.wk divq.wk h) divj.wk
    exact lt_irrefl _ _ (lt_congr (.eqRefl _) one hd.wk)
  have absent := RetainedCharacterColumn.sample_at_nonunit q o c (succ j) (Common.pos_of_one_le hq) ho unit
  exact (source_row _ _ _ _ _ _ _ _ _ _ _ (Common.pos_of_one_le hq)).eqTrans
    ((qmul_congr absent (.eqRefl _)).eqTrans (qmul_zero_left _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwoResidueCharacterRows
