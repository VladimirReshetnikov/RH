import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerFactorJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRescaledCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRescaledJet

/-! # The entry criterion over the tower

In degree one, `comparison_of_rescaled_jet` replaces the normalized read of
the product by one entry equality at each top word, with the integrality of
`p^(d + ⌊d/D⌋) G_j` in place of that of `p^(2d) G_j`. The step is
`rescaled_read`, in the degree-`D` presentation. Over the tower packet the
corresponding target identity is `FiniteSeries.tower_block_coefficient_target`.

* `tower_rescaled_read`: over the tower packet with parameter `X = f₀(Y)`, an
  entry equal to `blockCoefficient … d ⌊d/D⌋ (d mod D) y` has normalized read
  equal to the target vector of `y`.
* `tower_source_of_rescaled_core`: the actual product and projection
  witnesses before reading any of their entries.
* `tower_projected_jet_of_source`: recover the scalar criterion from
  these data and the homogeneous block of each output coefficient.
* `tower_projected_jet_of_rescaled_rows`, `original_jet_of_rescaled_rows`,
  `comparison_of_rescaled_rows`: the curve theorems over the tower with the
  read of the product of the factors replaced by the entry equality at each
  top word, and the integrality of `p^(2d) G_j` derived from that of
  `p^(d + ⌊d/D⌋) G_j`.

The inputs are those of `comparison_of_rescaled_jet` over the tower: the
curve rows, an equation for each factor, the integrality bound, and the entry
equality of the product with the block form of the coefficient. They carry the
curve and are not produced. -/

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

open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generatorRelation generator_relation_lt)

open LeanProofs.IPRA.Foundations.SequenceImageArray (subst_composedAs)

open LeanProofs.IPRA.Foundations.SequenceImageArray (imageArray)

open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generator_relation_lt)

open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr)
open LeanProofs.IPRA.Foundations.BlockComplement

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Over the tower packet, an entry in block form has normalized read equal to the target. -/
theorem tower_rescaled_read (a : FamilyNetwork n) (b F N₀ f D c S U V d Y j l y : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D)
    (hFD : Γ ⊢[PRAAx] D * c ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N₀)
    (monic : Γ ⊢[PRAAx] entry f c ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N₀) ⟶ lt (Syn.shift c) (var 0) ⟶
      dvd (Syn.shift (pw a.p (d+d))) (entry (Syn.shift f) (var 0))))
    (inv : Γ ⊢[PRAAx] coeffMul (pw a.p (d+d)) F (towerRelation a d F N₀ f D U) S U V ≐
      coeffUnit (pw a.p (d+d)) F (towerRelation a d F N₀ f D U) S)
    (hi : Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (d+quo d D))) y))
    (top : Γ ⊢[PRAAx] entry Y (FiniteSeries.wordIndex d (volume a.Q b a.m) j d) ≐
      blockCoefficient a.p (d+d) F (towerRelation a d F N₀ f D U) S
        (towerParameter a d F N₀ f D c S U) U d (quo d D) (rem d D) y) :
    Γ ⊢[PRAAx] normalizedRead a.p D d (volume a.Q b a.m) F (towerRelation a d F N₀ f D U) S
        (towerParameter a d F N₀ f D c S U) V Y j l ≐
      entry (target a.p d F (towerRelation a d F N₀ f D U) S y) l := by
  have split := div_mod_at (x := d) (Common.pos_of_one_le hD)
  have tgt := (tower_block_coefficient_target a.p F N₀ f D c S U V d (quo d D) (rem d D) y
    hp hd hF hD hFD size monic high split.andE₁ hi inv).andE₂
  exact entry_congr ((product_congr _ _ _ (.eqRefl _) top).eqTrans tgt) (.eqRefl _)

variable {M : PRAModel} {x : M.V}

/-- Positive-degree source data with the same conditional curve and factor
equations as the rescaled coefficient criterion. -/
theorem tower_source_of_rescaled_core (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (h g gp : PTm 2)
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
    (rows : le one d ∈ theory M x → homCurveInputs (composeBody projectBody packedEvalBody) s (theory M x) g (pw v.p (d+d)) F v.p G₀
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
    (_hD : le one D ∈ theory M x)
    (factors : le one d ∈ theory M x → factorInputs (theory M x) h g gp v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) z y yp) :
    le one d ∈ theory M x →
    towerSourceData v (theory M x) b F G₀ N₀ (fieldSequence v.p c N₀) D I E c S T U V d
      (residualProduct h (pw v.p (d+d)) F
        (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
        (fourierWeights H b v.m (e*(k*k))) z) := by
  intro hd
  exact tower_source_of_factor_rows s a₀ v gen h g gp b F G₀ N₀ D I E c S T U V d S₀ μ H e B k
    y Cc Xc Cr z yp hv hd hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk
    (rows hd) (factors hd)

/-- Read the scalar coefficient of an arbitrary cleared product through its
homogeneous block. The same source data can instead be projected after
multiplication in the full coefficient algebra. -/
theorem tower_projected_jet_of_source (v : FamilyNetwork 1)
    (b F G₀ N₀ D I E c S T U V d Y : PTm 1) (Gt : PTm 2)
    (hp : prime v.p ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x)
    (size : lt (succ F) N₀ ∈ theory M x) (hcN : lt c N₀ ∈ theory M x)
    (inv : (coeffMul (pw v.p (d+d)) F (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S U V ≐
      coeffUnit (pw v.p (d+d)) F (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S) ∈ theory M x)
    (hD : le one D ∈ theory M x)
    (data : le one d ∈ theory M x →
      towerSourceData v (theory M x) b F G₀ N₀ (fieldSequence v.p c N₀) D I E c S T U V d Y)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry Y (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    towerProjectedJet v (theory M x) b D I d Gt := by
  let f := fieldSequence v.p c N₀
  refine tower_jet_of_source v b F G₀ N₀ f D I E c S T U V d Y Gt hp data ?_ ?_
  · intro j w
    ipra_derive [hp,hD,hi := ints j w]
    exact (scalar_drop _ _ _ _ hp (block_complement_div_mod D d hD).andE₁ hi).andE₁
  · intro _R _X hd j l w _hl
    ipra_derive [hp,hd,hF,hD,hFD,size,hcN,inv,hi := ints j w,eq := top j w]
    exact tower_rescaled_read v b F N₀ f D c S U V d Y j l (inst2 Gt j (var 0))
      hp hd hF hD hFD size (monic_word_seq_top v.p c (polynomial v.p c) N₀ hcN)
      (monic_word_seq_high_dvd v.p c (polynomial v.p c) N₀ (pw v.p (d+d))) inv hi eq

/-- The same with the factor equations required only for `1 ≤ d`, the case in which they are
used. -/
theorem tower_projected_jet_of_rescaled_core (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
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
    (rows : le one d ∈ theory M x → homCurveInputs (composeBody projectBody packedEvalBody) s (theory M x) g (pw v.p (d+d)) F v.p G₀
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
    (factors : le one d ∈ theory M x → factorInputs (theory M x) h g gp v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) z y yp)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry (residualProduct h (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) z)
          (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    towerProjectedJet v (theory M x) b D I d Gt := by
  exact tower_projected_jet_of_source v b F G₀ N₀ D I E c S T U V d _ Gt hp hF hFD size hcN inv hD
    (tower_source_of_rescaled_core s a₀ v gen h g gp b F G₀ N₀ D I E c S T U V d S₀ μ H e B k
      y Cc Xc Cr z yp hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows hD factors)
    ints top

/-- The projection data over the tower from curve rows, factor equations and the entry equality
at each top word. -/
theorem tower_projected_jet_of_rescaled_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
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
    (hD : le one D ∈ theory M x)
    (factors : factorInputs (theory M x) h g gp v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) z y yp)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry (residualProduct h (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) z)
          (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    towerProjectedJet v (theory M x) b D I d Gt :=
  tower_projected_jet_of_rescaled_core s a₀ v gen h g gp Gt b F G₀ N₀ D I E c S T U V d S₀ μ H e B
    k y Cc Xc Cr z yp hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk (fun _ => rows) hD
    (fun _ => factors) ints top

/-- The original jet test from curve rows, factor equations and the entry equality. -/
theorem original_jet_of_rescaled_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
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
    (hD : le one D ∈ theory M x)
    (factors : factorInputs (theory M x) h g gp v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) z y yp)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry (residualProduct h (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) z)
          (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    originalJet v (theory M x) b D I d Gt := by
  have jet := tower_projected_jet_of_rescaled_rows s a₀ v gen h g gp Gt b F G₀ N₀ D I E c S T U V
    d S₀ μ H e B k y Cc Xc Cr z yp hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows hD factors ints top
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact original_jet_of_tower (curveNetwork s a₀ H d) b D I d Gt hp perm jet

/-- The comparison with the jet from curve rows, factor equations and the entry equality. -/
theorem comparison_of_rescaled_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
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
    (hD : le one D ∈ theory M x)
    (factors : factorInputs (theory M x) h g gp v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) z y yp)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry (residualProduct h (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) z)
          (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    comparison v (theory M x) b D d Gt := by
  have jet := tower_projected_jet_of_rescaled_rows s a₀ v gen h g gp Gt b F G₀ N₀ D I E c S T U V
    d S₀ μ H e B k y Cc Xc Cr z yp hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows hD factors ints top
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact comparison_of_tower_jet (curveNetwork s a₀ H d) gen b D I C d Gt hp perm hs jet

#print axioms tower_rescaled_read
#print axioms tower_source_of_rescaled_core
#print axioms tower_projected_jet_of_source
#print axioms tower_projected_jet_of_rescaled_core
#print axioms tower_projected_jet_of_rescaled_rows
#print axioms original_jet_of_rescaled_rows
#print axioms comparison_of_rescaled_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
