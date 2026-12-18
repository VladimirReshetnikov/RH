import IPRADerivations.Algebra.FiniteSeries.TowerPrescribedPoly
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFieldFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclotomicSites
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerFieldRoot

/-! # The tower over the computed field needs no hypothesis on the root

`tower_projection_of_field_root` takes a root of unity with separated powers in
the residue field of the tower, and three conditions on the defining
polynomial `f₀`. Here the tower is built on the irreducible polynomial that
the library computes, `polynomial p c`, of degree `c`. Its field has a root of
every order `H` dividing `p^c − 1`, with separated powers (`field_root`), and
its coefficient sequence `fieldSequence p c M` is monic by construction.

* `field_sequence_root`: the root of order `H` with separated powers in the
  residue field presented by `fieldSequence`.
* `computed_field_routes`: the Gram routes over the residue packet of that
  tower, from the labels of the network and the square condition on `H`.
* `tower_projection_of_computed_field`: `towerProjection` for the tower over
  the computed field, from the conditions on the sizes, the unit of the
  relation, the three conditions on the exponent, an array of residues of the
  coefficients, the labels of the network with a square condition on `H`, and
  the equation of the residue jet of the exponent with the gap family of the
  Fourier forms. There is no hypothesis on a root and none on `f₀`.
* `tower_projection_of_cyclotomic_field`: the same for the cyclotomic network
  of order `H`, whose routes and labels are theorems (`cyclotomic_routes`).

For the cyclotomic network the hypotheses that remain are conditions on sizes,
the unit of the relation, the conditions on the exponent, and the equation
with the gap family, which carries the curve. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Coefficients
open Primes (prime)
open MinorSubst (volume)
open HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Foundations.SequenceImageArray (arrayImage imageArray array_image_map)

open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)

open LeanProofs.IPRA.Algebra.FiniteSeries (separatedPowers subst_separatedPowers)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open ModularArithmetic (frameInverse period_of_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The coefficient sequence, of length `M`, of the monic polynomial of degree `c` whose relation
is the computed irreducible `polynomial p c`. -/
def fieldSequence (p c M : PTm n) : PTm n := monicWordSeq p c (polynomial p c) M

/-- The residue field presented by `fieldSequence` has a root of every order dividing
`p^c − 1`, with separated powers. -/
theorem field_sequence_root (p c M S₀ H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (hcM : Γ ⊢[PRAAx] lt c M)
    (hH : Γ ⊢[PRAAx] le one H) (hdiv : Γ ⊢[PRAAx] dvd H (WordField.size p c)) :
    Γ ⊢[PRAAx] separatedPowers p c
      (generatorRelation p c (residueVector p c (fieldSequence p c M))) S₀
      (fieldRoot p c S₀ H) H := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have rel := monic_word_seq_generator_relation p c (polynomial p c) M pos hcM (field_fits p c hp)
  unfold fieldSequence
  ipra_rw [rel] using [subst_separatedPowers]
  exact field_root p c S₀ H hp hc hH hdiv

/-- The leading coefficient of `fieldSequence` is one modulo every `q ≥ 2`. -/
theorem field_sequence_lead (p c M q : PTm n) (hcM : Γ ⊢[PRAAx] lt c M)
    (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (entry (fieldSequence p c M) c) q ≐ one := by
  have top : Γ ⊢[PRAAx] entry (fieldSequence p c M) c ≐ one :=
    monic_word_seq_top p c (polynomial p c) M hcM
  ipra_rw [top]
  exact (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two hq)) hq).andE₂

/-- The Gram routes over the residue packet of the tower over the computed field, from the labels
of the network. The root of the Fourier forms is the lift of `fieldRoot`. -/
theorem computed_field_routes (a : FamilyNetwork n)
    (b F G M D I E c T S₀ μ H K e B k : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (hFD : Γ ⊢[PRAAx] D * c ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) M)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * c ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hcM : Γ ⊢[PRAAx] lt c M) (hI : Γ ⊢[PRAAx] le one I) (hc : Γ ⊢[PRAAx] le two c)
    (hμ : Γ ⊢[PRAAx] le I (pw a.p μ))
    (hdiv : Γ ⊢[PRAAx] dvd H (WordField.size a.p c))
    (labels : Γ ⊢[PRAAx] labelRoutes a.p H a.Q K a.edges a.forward a.r)
    (inj : Γ ⊢[PRAAx] distinctResidues H a.Q K)
    (sq : Γ ⊢[PRAAx] H*e ≐ B*B) (hB : Γ ⊢[PRAAx] neg (dvd a.p B))
    (hk : Γ ⊢[PRAAx] neg (dvd a.p k)) :
    Γ ⊢[PRAAx] gramRoutes a.p G
      (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
      a.Q b a.m a.edges a.forward a.r
        (fourierForms a.p G
          (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
          (packedEval a.p G
          (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
          (coeffPower a.p G
            (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
            (MonicBasis.basis a.p G one) (pw a.p μ)) c (fieldRoot a.p c S₀ H))
          H a.Q b a.m K (frameInverse a.p B k))
        (fourierWeights H b a.m (e*(k*k))) ((b*a.m)*H) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have top : Γ ⊢[PRAAx] entry (fieldSequence a.p c M) c ≐ one := monic_word_seq_top a.p c (polynomial a.p c) M hcM
  have highp := monic_word_seq_high_dvd (Γ := Γ) a.p c (polynomial a.p c) M a.p
  have hID : Γ ⊢[PRAAx] le I D := le_congr (.eqRefl I) hIE (le_add_right I E)
  have hGF : Γ ⊢[PRAAx] le G F := le_congr hGI hFD (Common.mul_le_mul hID (le_refl c))
  have sizeG : Γ ⊢[PRAAx] lt (succ G) M := lt_of_le_of_lt (Common.succ_le_succ hGF) size
  have period := period_of_square a.p H e B hp sq hB
  have rootk := field_sequence_root a.p c M S₀ H hp (le_trans Common.one_le_two hc) hcM
    period.andE₁ hdiv
  have root := tower_residue_separated_powers a.p G M (fieldSequence a.p c M) I c T S₀ μ H
    (fieldRoot a.p c S₀ H) hp hG hGI hI sizeG hc top highp hμ rootk
  have hρ := generator_relation_lt (Γ := Γ) a.p G
    (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G)) pos
  exact fourier_resolution a.p G _ T _ H a.Q b a.m K a.edges a.forward a.inverse a.r e B k
    hp (le_trans Common.one_le_two hG) hρ perm
    (.andI period.andE₁ (.andI root (.andI inj (.andI labels (.andI sq (.andI hB hk))))))

/-- The tower projection for the tower over the computed field. -/
theorem tower_projection_of_computed_field (a : FamilyNetwork n)
    (b F G M D I E c S T U V d Λ Λ' P S₀ μ H K e B k : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * c ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) M)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * c ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hcM : Γ ⊢[PRAAx] lt c M) (hI : Γ ⊢[PRAAx] le one I) (hc : Γ ⊢[PRAAx] le two c)
    (hμ : Γ ⊢[PRAAx] le I (pw a.p μ))
    (inv : Γ ⊢[PRAAx] coeffMul (pw a.p (d+d)) F
      (generatorRelation (pw a.p (d+d)) F
        (substitutionVector (pw a.p (d+d)) F M (fieldSequence a.p c M) D (coeffScale (pw a.p (d+d)) F a.p U))) S U V ≐
      coeffUnit (pw a.p (d+d)) F
        (generatorRelation (pw a.p (d+d)) F
        (substitutionVector (pw a.p (d+d)) F M (fieldSequence a.p c M) D (coeffScale (pw a.p (d+d)) F a.p U))) S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d (volume a.Q b a.m)) (pw a.p (d+d)) F
      (wordLength d (volume a.Q b a.m)) P)
    (low : Γ ⊢[PRAAx] jetVanish (pw a.p (d+d)) F (wordLength d (volume a.Q b a.m)) P
      (FiniteSeries.wordBlock d (volume a.Q b a.m) * two))
    (norm : Γ ⊢[PRAAx] jetAdd (pw a.p (d+d)) F (wordLength d (volume a.Q b a.m))
      (jetZero (pw a.p (d+d)) F (wordLength d (volume a.Q b a.m))) P ≐ P)
    (image : Γ ⊢[PRAAx] arrayImage (composeBody projectBody packedEvalBody) Λ Λ'
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F)) a.r d)
    (hdiv : Γ ⊢[PRAAx] dvd H (WordField.size a.p c))
    (labels : Γ ⊢[PRAAx] labelRoutes a.p H a.Q K a.edges a.forward a.r)
    (inj : Γ ⊢[PRAAx] distinctResidues H a.Q K)
    (sq : Γ ⊢[PRAAx] H*e ≐ B*B) (hB : Γ ⊢[PRAAx] neg (dvd a.p B))
    (hk : Γ ⊢[PRAAx] neg (dvd a.p k))
    (gap : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody)
        (wordLength d (volume a.Q b a.m))
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F)) P ≐
      gapFamily a.p G
        (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
        (wordLength d (volume a.Q b a.m)) (volume a.Q b a.m)
        (fourierForms a.p G
          (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
          (packedEval a.p G
          (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
          (coeffPower a.p G
            (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
            (MonicBasis.basis a.p G one) (pw a.p μ)) c (fieldRoot a.p c S₀ H))
          H a.Q b a.m K (frameInverse a.p B k))
        (variableTable a.p G d (volume a.Q b a.m)) a.edges Λ' a.r d
        (fourierWeights H b a.m (e*(k*k))) ((b*a.m)*H)) :
    Γ ⊢[PRAAx] towerProjection a b F G M (fieldSequence a.p c M) D I E c S T U V d Λ P := by
  have hq : Γ ⊢[PRAAx] le two (pw a.p (d+d)) :=
    le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  exact tower_projection_of_gap_family a b F G M (fieldSequence a.p c M) D I E c S T U V d Λ Λ' P _ T _ _ _
    hp perm hd hF hFD size hG hGI hIE hcM (field_sequence_lead a.p c M _ hcM hq)
    (monic_word_seq_high_dvd a.p c (polynomial a.p c) M (pw a.p (d+d))) inv supp low norm image
    (generator_relation_lt a.p G _ (le_trans Common.one_le_two hp.andE₁))
    (computed_field_routes a b F G M D I E c T S₀ μ H K e B k hp perm hFD size hG hGI hIE hcM
      hI hc hμ hdiv labels inj sq hB hk) gap

/-- The tower projection for the cyclotomic network of order `H` over the computed field: the
routes and the labels are theorems. -/
theorem tower_projection_of_cyclotomic_field (a z : FamilyNetwork n)
    (b F G M D I E c S T U V d Λ Λ' P S₀ μ H e B k : PTm n)
    (hz : z = cyclotomicNetwork a H)
    (hp : Γ ⊢[PRAAx] prime z.p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * c ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) M)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * c ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hcM : Γ ⊢[PRAAx] lt c M) (hI : Γ ⊢[PRAAx] le one I) (hc : Γ ⊢[PRAAx] le two c)
    (hμ : Γ ⊢[PRAAx] le I (pw z.p μ))
    (inv : Γ ⊢[PRAAx] coeffMul (pw z.p (d+d)) F
      (generatorRelation (pw z.p (d+d)) F
        (substitutionVector (pw z.p (d+d)) F M (fieldSequence z.p c M) D (coeffScale (pw z.p (d+d)) F z.p U))) S U V ≐
      coeffUnit (pw z.p (d+d)) F
        (generatorRelation (pw z.p (d+d)) F
        (substitutionVector (pw z.p (d+d)) F M (fieldSequence z.p c M) D (coeffScale (pw z.p (d+d)) F z.p U))) S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d (volume z.Q b z.m)) (pw z.p (d+d)) F
      (wordLength d (volume z.Q b z.m)) P)
    (low : Γ ⊢[PRAAx] jetVanish (pw z.p (d+d)) F (wordLength d (volume z.Q b z.m)) P
      (FiniteSeries.wordBlock d (volume z.Q b z.m) * two))
    (norm : Γ ⊢[PRAAx] jetAdd (pw z.p (d+d)) F (wordLength d (volume z.Q b z.m))
      (jetZero (pw z.p (d+d)) F (wordLength d (volume z.Q b z.m))) P ≐ P)
    (image : Γ ⊢[PRAAx] arrayImage (composeBody projectBody packedEvalBody) Λ Λ'
      (pairT (pairT z.p F) (packedEvalData z.p G
        (generatorRelation z.p G (substitutionVector z.p G M (fieldSequence z.p c M) I (coeffZero z.p G))) T
        (MonicBasis.basis z.p G one) F)) z.r d)
    (hdiv : Γ ⊢[PRAAx] dvd H (WordField.size z.p c))
    (sq : Γ ⊢[PRAAx] H*e ≐ B*B) (hB : Γ ⊢[PRAAx] neg (dvd z.p B))
    (hk : Γ ⊢[PRAAx] neg (dvd z.p k))
    (gap : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody)
        (wordLength d (volume z.Q b z.m))
      (pairT (pairT z.p F) (packedEvalData z.p G
        (generatorRelation z.p G (substitutionVector z.p G M (fieldSequence z.p c M) I (coeffZero z.p G))) T
        (MonicBasis.basis z.p G one) F)) P ≐
      gapFamily z.p G
        (generatorRelation z.p G (substitutionVector z.p G M (fieldSequence z.p c M) I (coeffZero z.p G))) T
        (wordLength d (volume z.Q b z.m)) (volume z.Q b z.m)
        (fourierForms z.p G
          (generatorRelation z.p G (substitutionVector z.p G M (fieldSequence z.p c M) I (coeffZero z.p G))) T
          (packedEval z.p G
          (generatorRelation z.p G (substitutionVector z.p G M (fieldSequence z.p c M) I (coeffZero z.p G))) T
          (coeffPower z.p G
            (generatorRelation z.p G (substitutionVector z.p G M (fieldSequence z.p c M) I (coeffZero z.p G))) T
            (MonicBasis.basis z.p G one) (pw z.p μ)) c (fieldRoot z.p c S₀ H))
          H z.Q b z.m (ReducedResidues.labels H) (frameInverse z.p B k))
        (variableTable z.p G d (volume z.Q b z.m)) z.edges Λ' z.r d
        (fourierWeights H b z.m (e*(k*k))) ((b*z.m)*H)) :
    Γ ⊢[PRAAx] towerProjection z b F G M (fieldSequence z.p c M) D I E c S T U V d Λ P := by
  subst hz
  have sites := cyclotomic_routes a H e B hp sq hB
  exact tower_projection_of_computed_field (cyclotomicNetwork a H) b F G M D I E c S T U V d Λ Λ'
    P S₀ μ H (ReducedResidues.labels H) e B k hp sites.andE₁ hd hF hFD size hG hGI hIE hcM hI hc
    hμ inv supp low norm image hdiv sites.andE₂.andE₂ sites.andE₂.andE₁ sq hB hk gap

#print axioms field_sequence_root
#print axioms field_sequence_lead
#print axioms computed_field_routes
#print axioms tower_projection_of_computed_field
#print axioms tower_projection_of_cyclotomic_field

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
