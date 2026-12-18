import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerClearedJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs

/-! # The product of factors over the tower

In degree one, `comparison_of_factor_jet` takes, besides the curve rows, one
equation for each high-precision factor and the read of the weighted product
of the factors times a residual series. The step from the product to the
cleared source is `FiniteSeries.cleared_residual_factor`, which holds in any
packet and for any parameter. So it applies to the tower packet with its
parameter `X = f₀(Y)`.

* `word_orders_of_hom_curve_inputs`: the support and vanishing of the
  exponent of every form, from the curve rows under a coefficient map.
* `tower_factor_source_eq`: over the tower packet, the weighted product of the
  factors times the dilated residual is the cleared source
  `towerClearedSource` with the total prefactor and the weighted sum of the
  exponents.
* `tower_projected_jet_of_factor_rows`, `original_jet_of_factor_rows`,
  `comparison_of_factor_rows`: the curve theorems over the tower with the
  read of the cleared source replaced by the read of that product, given the
  factor equations `factorInputs`.

The inputs are those of `comparison_of_factor_jet` with the parameter packet
replaced by the tower over a residue field of degree at least two: the curve
rows, an equation for each factor, and the read of the product. They carry
the curve and are not produced. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Over the tower packet, the product of the factors times the residual is the cleared source
with the total prefactor and the weighted sum of the exponents. -/
theorem tower_factor_source_eq (h g gp : PTm 2) (a : FamilyNetwork n)
    (b F N₀ f D c S U d Cr Hn Wt z y yp : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hd : Γ ⊢[PRAAx] le one d) (hF : Γ ⊢[PRAAx] le one F)
    (rows : Γ ⊢[PRAAx] wordOrders g (pw a.p (d+d)) F d (volume a.Q b a.m)
      (FiniteSeries.wordBlock d (volume a.Q b a.m) * two) Hn y)
    (factors : Γ ⊢[PRAAx] factorMatches h g gp a.p (d+d) F (towerRelation a d F N₀ f D U) S
      (towerParameter a d F N₀ f D c S U) d (volume a.Q b a.m) Hn z y yp) :
    Γ ⊢[PRAAx] residualProduct h (pw a.p (d+d)) F (towerRelation a d F N₀ f D U) S a.p d
        (volume a.Q b a.m) Cr Hn Wt z ≐
      towerClearedSource a b d F N₀ f D c S U
        (totalPrefactor gp (pw a.p (d+d)) F (towerRelation a d F N₀ f D U) S d
          (volume a.Q b a.m) Cr Hn Wt yp)
        (weightedSum g (pw a.p (d+d)) F (wordLength d (volume a.Q b a.m)) Hn Wt y) := by
  have hq : Γ ⊢[PRAAx] le two (pw a.p (d+d)) :=
    le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  exact cleared_residual_factor h g gp a.p (d+d) F _ S _ d (volume a.Q b a.m) Cr Hn Wt z y yp
    hp hq hF (generator_relation_lt _ F _ (le_trans Common.one_le_two hq)) rows factors

variable {M : PRAModel} {x : M.V}

/-- The support and vanishing of the exponent of every form, from the curve rows. -/
theorem word_orders_of_hom_curve_inputs (φ : PTm 2) (s : CurveBranch) (gen : Generated M x)
    (f : PTm 2) (q F p G R T x' d L U W C X y : PTm 1)
    (rows : homCurveInputs φ s (theory M x) f q F p G R T x' d L U W C X y) :
    wordOrders f q F d L (FiniteSeries.wordBlock d L * two) W y ∈ theory M x := by
  unfold wordOrders
  dsimp only
  rw [all_iff gen]
  simp only [Fm.subst_imp,Fm.subst_and,subst_lt,subst_jetSupport,subst_jetVanish,
    subst_wordLength,subst_pairT,subst_inst2,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro i hi
  obtain ⟨Y,E,row⟩ := rows i hi
  have ctx := prepend row (by simp [Uses] : Uses (theory M x) [])
  have r := item ctx 0
  exact close (maximal M x) ctx (.andI r.andE₁ r.andE₂.andE₁)

/-- The projection data over the tower from curve rows and factor equations, with the read of
the product of the factors. -/
theorem tower_projected_jet_of_factor_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (h g gp Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d S₀ μ H e B k y Cc Xc Cr z yp : PTm 1)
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
    (factors : factorInputs (theory M x) h g gp v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) z y yp)
    (coeffs : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+d))) (inst2 Gt j (var 0))) ∈ theory M x)
    (read : ∀ j l : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x → lt l F ∈ theory M x →
      (normalizedRead v.p D d (volume v.Q b v.m) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) V
          (residualProduct h (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) z) j l ≐
        entry (target v.p d F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S (inst2 Gt j (var 0))) l) ∈ theory M x) :
    towerProjectedJet v (theory M x) b D I d Gt := by
  refine ⟨coeffs, fun hd => ?_⟩
  have proj := tower_projection_of_curve_rows s a₀ v gen g b F G₀ N₀ D I E c S T U V d S₀ μ H e B
    k y Cc Xc hv hd hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows
  have ord := word_orders_of_hom_curve_inputs _ s gen g _ _ _ _ _ _ _ _ _ _ _ _ _ y rows
  have eqs := matches_of_factor_inputs gen h g gp _ _ _ _ _ _ _ _ _ z y yp factors
  refine ⟨F, G₀, N₀, _, E, c, S, T, U, V,
    (totalPrefactor gp (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) yp), _, _, proj, ?_⟩
  intro j l w hl
  have ctx := prepend hp (prepend hd (prepend hF (prepend proj (prepend w (prepend ord
    (prepend eqs (prepend (read j l w hl) (by simp [Uses] : Uses (theory M x) []))))))))
  have clr := tower_cleared_source_read v b F G₀ N₀ (fieldSequence v.p c N₀) D I E c S T U V d _
    (totalPrefactor gp (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) yp) _ j l (item ctx 0) (item ctx 3) (item ctx 4)
  have src := tower_factor_source_eq h g gp v b F N₀ (fieldSequence v.p c N₀) D c S U d Cr ((b*v.m)*H)
    (fourierWeights H b v.m (e*(k*k))) z y yp (item ctx 0) (item ctx 1)
    (le_trans Common.one_le_two (item ctx 2)) (item ctx 5) (item ctx 6)
  exact close (maximal M x) ctx (clr.eqTrans ((normalized_read_congr v.p D d (volume v.Q b v.m) F
    _ S _ V _ _ j l src.eqSymm).eqTrans (item ctx 7)))

/-- The original jet test from curve rows and factor equations. -/
theorem original_jet_of_factor_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (h g gp Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d S₀ μ H e B k y Cc Xc Cr z yp : PTm 1)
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
    (factors : factorInputs (theory M x) h g gp v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) z y yp)
    (coeffs : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+d))) (inst2 Gt j (var 0))) ∈ theory M x)
    (read : ∀ j l : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x → lt l F ∈ theory M x →
      (normalizedRead v.p D d (volume v.Q b v.m) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) V
          (residualProduct h (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) z) j l ≐
        entry (target v.p d F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S (inst2 Gt j (var 0))) l) ∈ theory M x) :
    originalJet v (theory M x) b D I d Gt := by
  have jet := tower_projected_jet_of_factor_rows s a₀ v gen h g gp Gt b F G₀ N₀ D I E c S T U V d
    S₀ μ H e B k y Cc Xc Cr z yp hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows factors coeffs read
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact original_jet_of_tower (curveNetwork s a₀ H d) b D I d Gt hp perm jet

/-- The comparison with the jet from curve rows and factor equations. -/
theorem comparison_of_factor_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (h g gp Gt : PTm 2)
    (b F G₀ N₀ D I C E c S T U V d S₀ μ H e B k y Cc Xc Cr z yp : PTm 1)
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
    (factors : factorInputs (theory M x) h g gp v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) z y yp)
    (coeffs : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+d))) (inst2 Gt j (var 0))) ∈ theory M x)
    (read : ∀ j l : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x → lt l F ∈ theory M x →
      (normalizedRead v.p D d (volume v.Q b v.m) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) V
          (residualProduct h (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) z) j l ≐
        entry (target v.p d F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S (inst2 Gt j (var 0))) l) ∈ theory M x) :
    comparison v (theory M x) b D d Gt := by
  have jet := tower_projected_jet_of_factor_rows s a₀ v gen h g gp Gt b F G₀ N₀ D I E c S T U V d
    S₀ μ H e B k y Cc Xc Cr z yp hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows factors coeffs read
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact comparison_of_tower_jet (curveNetwork s a₀ H d) gen b D I C d Gt hp perm hs jet

#print axioms tower_factor_source_eq
#print axioms word_orders_of_hom_curve_inputs
#print axioms tower_projected_jet_of_factor_rows
#print axioms original_jet_of_factor_rows
#print axioms comparison_of_factor_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
