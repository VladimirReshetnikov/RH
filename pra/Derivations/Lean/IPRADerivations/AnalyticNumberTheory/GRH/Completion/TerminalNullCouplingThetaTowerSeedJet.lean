import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerComputedJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeedInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTwistedInputs

/-! # The seed and twist-cycle tests over the tower

In degree one the divisibility test on the computed factor family also
follows from a twist seed at each form (`computed_of_seed_inputs`: a scalar
lift at a ramified prime, a split extension at an inert prime) and from a
cyclic norm criterion at each form (`computed_of_twisted_inputs`). The lemmas
behind them (`curve_twist_divisible`, `curve_extension_divisible`,
`curve_cycle_divisible`) hold in any packet and for any parameter.

* `computed_of_hom_seed`, `computed_of_hom_twisted`: `computedInputs` from
  `seedInputs` and from `twistedInputs`, in any packet, with the support and
  vanishing of the exponents read from curve rows under a coefficient map.
* `comparison_of_seed_rows`, `comparison_of_twisted_rows`, with the
  corresponding statements for `towerProjectedJet` and `originalJet`: the
  curve theorems over the tower with the divisibility tests replaced by the
  seed tests or by the twist-cycle tests.

With these every stage of the degree-one chain between the curve rows and the
comparison has a counterpart over the tower. The inputs carry the curve and
are not produced. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)

open LeanProofs.IPRA.Foundations.SequenceImageArray (imageArray)
open ModularArithmetic (frameInverse)
open Coefficients

open LeanProofs.IPRA.Foundations.SequenceImageArray (arrayImage)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generatorRelation generator_relation_lt)

open LeanProofs.IPRA.Foundations.SequenceImageArray (composedAs subst_composedAs array_image_compose
  array_image_map)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)

open LeanProofs.IPRA.Foundations.SequenceImageArray (imageArray)

open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generator_relation_lt)
open TerminalModelInstances (all_iff)

open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr)
open LeanProofs.IPRA.Foundations.BlockComplement

variable {M : PRAModel} {x : M.V}

/-- The divisibility tests on the computed family from the seed tests, in any packet with any
parameter. -/
theorem computed_of_hom_seed (φ₀ : PTm 2) (s : CurveBranch) (l f : PTm 2)
    (p F R S X d L W r h z u p' G R' T x' U C' X' : PTm 1)
    (hp : prime p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hF : le one F ∈ theory M x) (hR : lt R (pw (pw p (d+d)) F) ∈ theory M x)
    (rows : homCurveInputs φ₀ s (theory M x) f (pw p (d+d)) F p' G R' T x' d L U W C' X' u)
    (tests : seedInputs s (theory M x) l f p (d+d) F R S X d L W r h z u) :
    computedInputs (theory M x) l f p (d+d) F R S X d L W r h z u := by
  intro i hi
  obtain ⟨_,_,row⟩ := rows i hi
  obtain ⟨form,ord,seed⟩ := tests i hi
  refine ⟨form,ord,?_⟩
  cases s with
  | ramified =>
    obtain ⟨w,W₀,hw,matchY⟩ := seed
    have ctx := prepend hp (prepend hd (prepend hF (prepend hR (prepend row (prepend form
      (prepend ord (prepend hw (prepend matchY (by simp [Uses] : Uses (theory M x) [])))))))))
    have corr := item ctx 4
    have pos := le_trans (item ctx 1) (le_add_right d d)
    exact close (maximal M x) ctx (curve_twist_divisible p (d+d) F R S X d L r h
      (inst2 l i z) (inst2 f i u) one _ _ W₀ (item ctx 0) pos (item ctx 2) (item ctx 3)
      (le_add_right d d) corr.andE₁ corr.andE₂.andE₁ (item ctx 5) (item ctx 6)
      (prime_twist_equations _ _ _ _ _ _ _ w _ _ _ (item ctx 0) pos (item ctx 2) (item ctx 3)
        (item ctx 7) (item ctx 8)))
  | inert =>
    obtain ⟨φ,ψ,J,P,Q,u₀,v₀,w,g,H₀,W₀,maps,hg,res,matchY⟩ := seed
    have ctx := prepend hp (prepend hd (prepend hF (prepend hR (prepend row (prepend form
      (prepend ord (prepend maps (prepend hg (prepend res (prepend matchY
      (by simp [Uses] : Uses (theory M x) [])))))))))))
    have corr := item ctx 4
    have pos := le_trans (item ctx 1) (le_add_right d d)
    have ext := item ctx 7
    exact close (maximal M x) ctx (curve_extension_divisible φ ψ p (d+d) F R S X d L r h
      (inst2 l i z) (inst2 f i u) J P Q u₀ v₀ two _ g W₀ (item ctx 0) pos (item ctx 2)
      (item ctx 3) (le_add_right d d) corr.andE₁ corr.andE₂.andE₁ (item ctx 5) (item ctx 6) ext
      (square_twist_equations _ _ _ _ _ _ _ w _ H₀ _ _ _ (item ctx 0) pos ext.andE₁
        ext.andE₂.andE₁ (item ctx 8) (item ctx 9) (item ctx 10)))

/-- The divisibility tests on the computed family from the twist-cycle tests, in any packet with
any parameter. The branch enters only through the curve rows. -/
theorem computed_of_hom_twisted (φ₀ : PTm 2) (s : CurveBranch) (l f : PTm 2)
    (p F R S X d L W r h z u p' G R' T x' U C' X' : PTm 1)
    (hp : prime p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hF : le one F ∈ theory M x) (hR : lt R (pw (pw p (d+d)) F) ∈ theory M x)
    (rows : homCurveInputs φ₀ s (theory M x) f (pw p (d+d)) F p' G R' T x' d L U W C' X' u)
    (tests : twistedInputs (theory M x) l f p (d+d) F R S X d L W r h z u) :
    computedInputs (theory M x) l f p (d+d) F R S X d L W r h z u := by
  intro i hi
  obtain ⟨_,_,row⟩ := rows i hi
  obtain ⟨form,ord,e,v,t,C,he,hW,step,cycle,norm⟩ := tests i hi
  refine ⟨form,ord,?_⟩
  have ctx := prepend hp (prepend hd (prepend hF (prepend hR (prepend row (prepend form
    (prepend ord (prepend he (prepend hW (prepend step (prepend cycle (prepend norm
    (by simp [Uses] : Uses (theory M x) []))))))))))))
  have corr := item ctx 4
  exact close (maximal M x) ctx (curve_cycle_divisible p (d+d) F R S X d L r h
    (inst2 l i z) (inst2 f i u) e v t C (item ctx 0) (le_trans (item ctx 1) (le_add_right d d))
    (item ctx 2) (item ctx 3) (le_add_right d d) (item ctx 7) corr.andE₁ corr.andE₂.andE₁
    (item ctx 5) (item ctx 6) (item ctx 8) (item ctx 9) (item ctx 10) (item ctx 11))

/-- The projection data over the tower from curve rows and the seed tests. -/
theorem tower_projected_jet_of_seed_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (l g Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d S₀ μ H e B k y Cc Xc Cr r hh z : PTm 1)
    (hv : v = curveNetwork s a₀ H d)
    (hp : prime v.p ∈ theory M x) (valid : s.guard v.p ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x) (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x) (hIE : (I + E ≐ D) ∈ theory M x)
    (hcN : lt c N₀ ∈ theory M x) (hI : le one I ∈ theory M x) (hc : le two c ∈ theory M x)
    (hμ : le I (pw v.p μ) ∈ theory M x)
    (inv : (coeffMul (pw v.p (d+d)) F
      (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S U V ≐
      coeffUnit (pw v.p (d+d)) F
        (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S) ∈ theory M x)
    (hdiv : dvd H (WordField.size v.p c) ∈ theory M x)
    (sq : (H*e ≐ B*B) ∈ theory M x) (hB : neg (dvd v.p B) ∈ theory M x) (hk : neg (dvd v.p k) ∈ theory M x)
    (rows : homCurveInputs (composeBody projectBody packedEvalBody) s (theory M x) g (pw v.p (d+d)) F v.p G₀
      (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      d (volume v.Q b v.m)
        (fourierForms v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (packedEval v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (coeffPower v.p G₀
            (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
            (MonicBasis.basis v.p G₀ one) (pw v.p μ)) c (fieldRoot v.p c S₀ H))
          H v.Q b v.m (ReducedResidues.labels H) (frameInverse v.p B k))
        ((b*v.m)*H) Cc Xc y)
    (hD : le one D ∈ theory M x)
    (tests : seedInputs s (theory M x) l g v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) r hh z y)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry (residualProduct
            (curveProgram l v.p (d+d) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
              (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) r hh z)
            (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) (var 0))
          (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    towerProjectedJet v (theory M x) b D I d Gt := by
  refine tower_projected_jet_of_computed_core s a₀ v gen l g Gt b F G₀ N₀ D I E c S T U V d S₀ μ H
    e B k y Cc Xc Cr r hh z hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk (fun _ => rows) hD (fun hd => ?_) ints top
  have ctx := prepend hp (prepend hd (prepend hF (by simp [Uses] : Uses (theory M x) [])))
  have hq := le_trans (item ctx 0).andE₁ (le_base_pw (le_trans (item ctx 1) (le_add_right d d)))
  exact computed_of_hom_seed _ s l g v.p F _ S _ d _ _ r hh z y _ _ _ _ _ _ Cc Xc hp hd
    (close (maximal M x) ctx (le_trans Common.one_le_two (item ctx 2)))
    (close (maximal M x) ctx (generator_relation_lt _ F _ (le_trans Common.one_le_two hq)))
    rows tests

/-- The original jet test from curve rows and the seed tests. -/
theorem original_jet_of_seed_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (l g Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d S₀ μ H e B k y Cc Xc Cr r hh z : PTm 1)
    (hv : v = curveNetwork s a₀ H d)
    (hp : prime v.p ∈ theory M x) (valid : s.guard v.p ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x) (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x) (hIE : (I + E ≐ D) ∈ theory M x)
    (hcN : lt c N₀ ∈ theory M x) (hI : le one I ∈ theory M x) (hc : le two c ∈ theory M x)
    (hμ : le I (pw v.p μ) ∈ theory M x)
    (inv : (coeffMul (pw v.p (d+d)) F
      (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S U V ≐
      coeffUnit (pw v.p (d+d)) F
        (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S) ∈ theory M x)
    (hdiv : dvd H (WordField.size v.p c) ∈ theory M x)
    (sq : (H*e ≐ B*B) ∈ theory M x) (hB : neg (dvd v.p B) ∈ theory M x) (hk : neg (dvd v.p k) ∈ theory M x)
    (rows : homCurveInputs (composeBody projectBody packedEvalBody) s (theory M x) g (pw v.p (d+d)) F v.p G₀
      (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      d (volume v.Q b v.m)
        (fourierForms v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (packedEval v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (coeffPower v.p G₀
            (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
            (MonicBasis.basis v.p G₀ one) (pw v.p μ)) c (fieldRoot v.p c S₀ H))
          H v.Q b v.m (ReducedResidues.labels H) (frameInverse v.p B k))
        ((b*v.m)*H) Cc Xc y)
    (hD : le one D ∈ theory M x)
    (tests : seedInputs s (theory M x) l g v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) r hh z y)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry (residualProduct
            (curveProgram l v.p (d+d) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
              (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) r hh z)
            (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) (var 0))
          (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    originalJet v (theory M x) b D I d Gt := by
  have jet := tower_projected_jet_of_seed_rows s a₀ v gen l g Gt b F G₀ N₀ D I E c S T U V d
    S₀ μ H e B k y Cc Xc Cr r hh z hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows hD tests ints top
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact original_jet_of_tower (curveNetwork s a₀ H d) b D I d Gt hp perm jet

/-- The comparison with the jet from curve rows and the seed tests. -/
theorem comparison_of_seed_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (l g Gt : PTm 2)
    (b F G₀ N₀ D I C E c S T U V d S₀ μ H e B k y Cc Xc Cr r hh z : PTm 1)
    (hv : v = curveNetwork s a₀ H d)
    (hs : scales v.p D I C ∈ theory M x)
    (hp : prime v.p ∈ theory M x) (valid : s.guard v.p ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x) (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x) (hIE : (I + E ≐ D) ∈ theory M x)
    (hcN : lt c N₀ ∈ theory M x) (hI : le one I ∈ theory M x) (hc : le two c ∈ theory M x)
    (hμ : le I (pw v.p μ) ∈ theory M x)
    (inv : (coeffMul (pw v.p (d+d)) F
      (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S U V ≐
      coeffUnit (pw v.p (d+d)) F
        (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S) ∈ theory M x)
    (hdiv : dvd H (WordField.size v.p c) ∈ theory M x)
    (sq : (H*e ≐ B*B) ∈ theory M x) (hB : neg (dvd v.p B) ∈ theory M x) (hk : neg (dvd v.p k) ∈ theory M x)
    (rows : homCurveInputs (composeBody projectBody packedEvalBody) s (theory M x) g (pw v.p (d+d)) F v.p G₀
      (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      d (volume v.Q b v.m)
        (fourierForms v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (packedEval v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (coeffPower v.p G₀
            (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
            (MonicBasis.basis v.p G₀ one) (pw v.p μ)) c (fieldRoot v.p c S₀ H))
          H v.Q b v.m (ReducedResidues.labels H) (frameInverse v.p B k))
        ((b*v.m)*H) Cc Xc y)
    (hD : le one D ∈ theory M x)
    (tests : seedInputs s (theory M x) l g v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) r hh z y)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry (residualProduct
            (curveProgram l v.p (d+d) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
              (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) r hh z)
            (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) (var 0))
          (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    comparison v (theory M x) b D d Gt := by
  have jet := tower_projected_jet_of_seed_rows s a₀ v gen l g Gt b F G₀ N₀ D I E c S T U V d
    S₀ μ H e B k y Cc Xc Cr r hh z hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows hD tests ints top
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact comparison_of_tower_jet (curveNetwork s a₀ H d) gen b D I C d Gt hp perm hs jet

/-- The projection data over the tower from curve rows and the twist-cycle tests. -/
theorem tower_projected_jet_of_twisted_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (l g Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d S₀ μ H e B k y Cc Xc Cr r hh z : PTm 1)
    (hv : v = curveNetwork s a₀ H d)
    (hp : prime v.p ∈ theory M x) (valid : s.guard v.p ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x) (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x) (hIE : (I + E ≐ D) ∈ theory M x)
    (hcN : lt c N₀ ∈ theory M x) (hI : le one I ∈ theory M x) (hc : le two c ∈ theory M x)
    (hμ : le I (pw v.p μ) ∈ theory M x)
    (inv : (coeffMul (pw v.p (d+d)) F
      (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S U V ≐
      coeffUnit (pw v.p (d+d)) F
        (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S) ∈ theory M x)
    (hdiv : dvd H (WordField.size v.p c) ∈ theory M x)
    (sq : (H*e ≐ B*B) ∈ theory M x) (hB : neg (dvd v.p B) ∈ theory M x) (hk : neg (dvd v.p k) ∈ theory M x)
    (rows : homCurveInputs (composeBody projectBody packedEvalBody) s (theory M x) g (pw v.p (d+d)) F v.p G₀
      (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      d (volume v.Q b v.m)
        (fourierForms v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (packedEval v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (coeffPower v.p G₀
            (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
            (MonicBasis.basis v.p G₀ one) (pw v.p μ)) c (fieldRoot v.p c S₀ H))
          H v.Q b v.m (ReducedResidues.labels H) (frameInverse v.p B k))
        ((b*v.m)*H) Cc Xc y)
    (hD : le one D ∈ theory M x)
    (tests : twistedInputs (theory M x) l g v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) r hh z y)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry (residualProduct
            (curveProgram l v.p (d+d) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
              (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) r hh z)
            (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) (var 0))
          (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    towerProjectedJet v (theory M x) b D I d Gt := by
  refine tower_projected_jet_of_computed_core s a₀ v gen l g Gt b F G₀ N₀ D I E c S T U V d S₀ μ H
    e B k y Cc Xc Cr r hh z hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk (fun _ => rows) hD (fun hd => ?_) ints top
  have ctx := prepend hp (prepend hd (prepend hF (by simp [Uses] : Uses (theory M x) [])))
  have hq := le_trans (item ctx 0).andE₁ (le_base_pw (le_trans (item ctx 1) (le_add_right d d)))
  exact computed_of_hom_twisted _ s l g v.p F _ S _ d _ _ r hh z y _ _ _ _ _ _ Cc Xc hp hd
    (close (maximal M x) ctx (le_trans Common.one_le_two (item ctx 2)))
    (close (maximal M x) ctx (generator_relation_lt _ F _ (le_trans Common.one_le_two hq)))
    rows tests

/-- The original jet test from curve rows and the twist-cycle tests. -/
theorem original_jet_of_twisted_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (l g Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d S₀ μ H e B k y Cc Xc Cr r hh z : PTm 1)
    (hv : v = curveNetwork s a₀ H d)
    (hp : prime v.p ∈ theory M x) (valid : s.guard v.p ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x) (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x) (hIE : (I + E ≐ D) ∈ theory M x)
    (hcN : lt c N₀ ∈ theory M x) (hI : le one I ∈ theory M x) (hc : le two c ∈ theory M x)
    (hμ : le I (pw v.p μ) ∈ theory M x)
    (inv : (coeffMul (pw v.p (d+d)) F
      (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S U V ≐
      coeffUnit (pw v.p (d+d)) F
        (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S) ∈ theory M x)
    (hdiv : dvd H (WordField.size v.p c) ∈ theory M x)
    (sq : (H*e ≐ B*B) ∈ theory M x) (hB : neg (dvd v.p B) ∈ theory M x) (hk : neg (dvd v.p k) ∈ theory M x)
    (rows : homCurveInputs (composeBody projectBody packedEvalBody) s (theory M x) g (pw v.p (d+d)) F v.p G₀
      (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      d (volume v.Q b v.m)
        (fourierForms v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (packedEval v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (coeffPower v.p G₀
            (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
            (MonicBasis.basis v.p G₀ one) (pw v.p μ)) c (fieldRoot v.p c S₀ H))
          H v.Q b v.m (ReducedResidues.labels H) (frameInverse v.p B k))
        ((b*v.m)*H) Cc Xc y)
    (hD : le one D ∈ theory M x)
    (tests : twistedInputs (theory M x) l g v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) r hh z y)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry (residualProduct
            (curveProgram l v.p (d+d) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
              (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) r hh z)
            (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) (var 0))
          (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    originalJet v (theory M x) b D I d Gt := by
  have jet := tower_projected_jet_of_twisted_rows s a₀ v gen l g Gt b F G₀ N₀ D I E c S T U V d
    S₀ μ H e B k y Cc Xc Cr r hh z hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows hD tests ints top
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact original_jet_of_tower (curveNetwork s a₀ H d) b D I d Gt hp perm jet

/-- The comparison with the jet from curve rows and the twist-cycle tests. -/
theorem comparison_of_twisted_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (l g Gt : PTm 2)
    (b F G₀ N₀ D I C E c S T U V d S₀ μ H e B k y Cc Xc Cr r hh z : PTm 1)
    (hv : v = curveNetwork s a₀ H d)
    (hs : scales v.p D I C ∈ theory M x)
    (hp : prime v.p ∈ theory M x) (valid : s.guard v.p ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x) (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x) (hIE : (I + E ≐ D) ∈ theory M x)
    (hcN : lt c N₀ ∈ theory M x) (hI : le one I ∈ theory M x) (hc : le two c ∈ theory M x)
    (hμ : le I (pw v.p μ) ∈ theory M x)
    (inv : (coeffMul (pw v.p (d+d)) F
      (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S U V ≐
      coeffUnit (pw v.p (d+d)) F
        (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S) ∈ theory M x)
    (hdiv : dvd H (WordField.size v.p c) ∈ theory M x)
    (sq : (H*e ≐ B*B) ∈ theory M x) (hB : neg (dvd v.p B) ∈ theory M x) (hk : neg (dvd v.p k) ∈ theory M x)
    (rows : homCurveInputs (composeBody projectBody packedEvalBody) s (theory M x) g (pw v.p (d+d)) F v.p G₀
      (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      d (volume v.Q b v.m)
        (fourierForms v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (packedEval v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (coeffPower v.p G₀
            (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
            (MonicBasis.basis v.p G₀ one) (pw v.p μ)) c (fieldRoot v.p c S₀ H))
          H v.Q b v.m (ReducedResidues.labels H) (frameInverse v.p B k))
        ((b*v.m)*H) Cc Xc y)
    (hD : le one D ∈ theory M x)
    (tests : twistedInputs (theory M x) l g v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) r hh z y)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry (residualProduct
            (curveProgram l v.p (d+d) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
              (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) r hh z)
            (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) (var 0))
          (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    comparison v (theory M x) b D d Gt := by
  have jet := tower_projected_jet_of_twisted_rows s a₀ v gen l g Gt b F G₀ N₀ D I E c S T U V d
    S₀ μ H e B k y Cc Xc Cr r hh z hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows hD tests ints top
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact comparison_of_tower_jet (curveNetwork s a₀ H d) gen b D I C d Gt hp perm hs jet

#print axioms computed_of_hom_seed
#print axioms computed_of_hom_twisted
#print axioms tower_projected_jet_of_seed_rows
#print axioms comparison_of_seed_rows
#print axioms tower_projected_jet_of_twisted_rows
#print axioms comparison_of_twisted_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
