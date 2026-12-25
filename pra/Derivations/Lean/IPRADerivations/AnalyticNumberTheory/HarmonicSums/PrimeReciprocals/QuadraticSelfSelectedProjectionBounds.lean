import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelColumnsTest
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableDegreeMultiplicity
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedCover
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTablePrimeKernelSelection
import IPRADerivations.DiophantineNumberTheory.ResidueCharacter

/-! # Unconditional self-`SelectedProjection` and `card ≤ 2` bounds for `ℤ[i]` and `𝒪_{-d}`

Proves in embedded iPRA (outside `GRH/` and `Riemann/`):

1. **Section 1 (Unconditional Quadratic Reciprocity Legendre flip for `d + 1 = 4c`)**:
   - `disc_parities_three`: `prime d` and `d + 1 = 4c` give `par d = 1` and `par (half d) = 1`.
   - `rb_flip_of_neg_mul_one`: for odd primes `d < m` with `d ≡ 3 (mod 4)`,
     `rb m (pred m * d) = 1` implies `rb d m = 1` unconditionally in BOTH cases
     `m ≡ 1 (mod 4)` and `m ≡ 3 (mod 4)`.
   - `rb_neg_mul_one_of_negSquareWitness`: evaluates a supported `NegSquareWitness`
     (`J² + d₀·e = 0`) at a degree-1 prime kernel of `p.enlarged` over `m` to get
     `rb m (pred m * d₀) = 1`.
   - `rb_d_one_of_negSquareWitness`: combines the two to give `rb d m = 1` unconditionally.
   - `quadratic_prime_kernel_zero_of_gt`: drops `hodd`, `hcop`, and `hleg` from
     `quadratic_prime_kernel_zero`, requiring only `le (two + d) m`.
   - `quadratic_ordered_step_zero_of_gt`: upgrades
     `ClassTablePrimeKernelSelection.quadratic_ordered_step_zero` by dropping `hodd`, `hcop`,
     and `hleg` — requiring only `le (two + d) m`.

2. **Section 2 (`KernelLE` degree divisibility and self-`SelectedProjection`)**:
   - `eq_prime_of_dvd_of_two_le`: any divisor `k ≥ 2` of a prime `p` equals `p`.
   - `kernelDegree_dvd_of_kernelLE`: `KernelLE M x E d p T V` implies
     `dvd (kernelDegree E (identityMat d) d V p) (kernelDegree E (identityMat d) d T p)`.
   - `degreeMatchMap`, `modulusFilter`, and `classTable_self_degree_projects` (atomic
     `PTm 1` parameters — zero `sieveCutoff` or `OrderProgram` in scope).
   - Opaque-`OrderProgram` bridges:
     `orderProgram_self_selectedProjection`, `orderProgram_self_tagImage_card_le`,
     `orderProgram_self_quotient_card_le`, `orderProgram_normTags_self_selectedProjection`,
     `orderProgram_normTags_self_card_le`.

3. **Section 3 (Unconditional `SelectedProjection` and `card ≤ 2` bounds)**:
   - `binaryZero_self_selectedProjection`, `binaryZero_tagImage_card_le_two`.
   - `quadratic_self_selectedProjection`, `quadratic_tagImage_card_le_two`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_assoc matAdd_comm matAdd_congr_matEq matAdd_neg_cancel matAdd_zero_left
   matAdd_zero_right matMul_zero_right matNeg matNeg_congr_matEq zeroMat)
open LeanProofs.IPRA.Analysis.RationalCosetCode
  (code code_eq_of_difference columnsIn)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (projection)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect integer_add integer_zero)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
open LeanProofs.IPRA.Analysis.RationalKernelProduct (cancel_left)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat matEq matEq_refl matEq_symm matEq_trans)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_congr_matEq)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matAdd_cancel_right matSub_congr_matEq matSub_self)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (nat_scale_add nat_scale_congr)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (algMul)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.IndependentSets (half_double_succ)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares (odd_of_prime_ne_two)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.DiophantineNumberTheory.PairProduct (sqB sq_search_no_root)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticReciprocity (sign_eq)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticReciprocityGoal (signBit assumptions)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticSupplements (minus_one_law rb_of_sign_zero)
open LeanProofs.IPRA.DiophantineNumberTheory.ReciprocityClasses (qr_equal_left qr_opposite)
open LeanProofs.IPRA.DiophantineNumberTheory.ResidueCharacter (rb_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.UnitInvolution (unit_of_lt)
open LeanProofs.IPRA.DiophantineNumberTheory.WilsonProduct (pred_pos)
open LeanProofs.IPRA.Division (rem_add_congr_all rem_add_mul rem_idempotent)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BoundedReflection (eq_of_eqb one_ne_zero)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.NaturalHistogram (count_le_of_inclusion)

-- ============================================================================
-- Section 1: Pure `{Γ}` helpers and unconditional QR Legendre flip (d + 1 = 4c)
-- ============================================================================

section PureHelpers

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem lt_two_add (d : PTm n) : Γ ⊢[PRAAx] lt d (two + d) :=
  le_of_eq_add (d := one) (by ipra_ring)

private theorem coprime_of_prime_lt {d m : PTm n}
    (hd : Γ ⊢[PRAAx] prime d) (hm : Γ ⊢[PRAAx] prime m) (hdm : Γ ⊢[PRAAx] lt d m) :
    Γ ⊢[PRAAx] gcd d m ≐ one := by
  have hp1 := Common.pos_of_one_le (le_of_lt hm.andE₁)
  have hd1 := Common.pos_of_one_le (le_of_lt hd.andE₁)
  exact gcd_comm_one hd1 (gcd_comm_one hp1 (unit_of_lt hm hd1 hdm))

private theorem nat_scale_zero_qsp (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode zero) A M N) (zeroMat M N) M N :=
  matAdd_cancel_right (ipra_chain matEq_trans [
    nat_scale_add zero zero A M N,
    nat_scale_congr A M N (zero_add zero),
    matEq_symm (matAdd_zero_left (scaleMat (natCode zero) A M N) M N)])

private theorem code_congr_matEq_qsp {A d X Y : PTm n}
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d))
    (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (h : Γ ⊢[PRAAx] matEq X Y d one) :
    Γ ⊢[PRAAx] code A d X ≐ code A d Y :=
  code_eq_of_difference ia nz hd ix iy (integer_zero d one)
    (ipra_chain matEq_trans [
      matSub_congr_matEq h (matEq_refl Y d one),
      matSub_self Y d one,
      matEq_symm (matMul_zero_right d d one A)])

private theorem matEq_neg_of_add_zero {A B R C : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matAdd A B R C) (zeroMat R C) R C) :
    Γ ⊢[PRAAx] matEq A (matNeg B R C) R C := by
  have h0 : Γ ⊢[PRAAx] matEq (matAdd (matAdd A B R C) (matNeg B R C) R C)
      (matAdd (zeroMat R C) (matNeg B R C) R C) R C :=
    matAdd_congr_matEq h (matEq_refl _ _ _)
  have h1 : Γ ⊢[PRAAx] matEq (matAdd (matAdd A B R C) (matNeg B R C) R C) A R C :=
    ipra_chain matEq_trans [
      matAdd_assoc A B (matNeg B R C) R C,
      matAdd_congr_matEq (matEq_refl _ _ _) (matAdd_neg_cancel B R C),
      matAdd_zero_right A R C]
  exact ipra_chain matEq_trans [matEq_symm h1, h0, matAdd_zero_left _ R C]

private theorem basis_full_qsp {p : OrderProgram} {Δ : List (Fm PTm 1)}
    (ord : Δ ⊢[PRAAx] orderData p.E p.e p.d p.D) :
    Δ ⊢[PRAAx] integerRect p.basis p.d p.d ⋏ le one (weight p.basis p.d) := by
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a, hc, _⟩
  exact stage_full ord a hc (le_refl p.d)

private theorem embedOver_negSquare {p : OrderProgram} {J d₀ : PTm 1} {Δ : List (Fm PTm 1)}
    (ord : Δ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (iJ : Δ ⊢[PRAAx] integerRect J p.d one)
    (sqJ : Δ ⊢[PRAAx] matEq (matAdd (algMul p.E p.d J J) (scaleMat (natCode d₀) p.e p.d one) p.d one)
      (zeroMat p.d one) p.d one) :
    Δ ⊢[PRAAx] matEq (matAdd (algMul p.enlarged.E p.d (embedOver p J) (embedOver p J))
      (scaleMat (natCode d₀) p.enlarged.e p.d one) p.d one)
      (zeroMat p.d one) p.d one := by
  have hneg_sq := matEq_neg_of_add_zero sqJ
  have hemb_JJ := embedOver_spec ord (integer_product ord.andE₂.andE₁ iJ iJ)
  have hemb_sc := embedOver_spec ord (integer_scale d₀ ord.andE₂.andE₂.andE₁)
  have h1 := matEq_symm (embedOver_mul ord iJ iJ)
  have h3 := embedOver_scale d₀ ord ord.andE₂.andE₂.andE₁
  have f := basis_full_qsp ord
  have hprod_eq := cancel_left f.andE₂ (ipra_chain matEq_trans [
    hemb_JJ.andE₂,
    scaleMat_congr_matEq (RationalDivision.rationalEq_refl _) hneg_sq,
    RationalMatrixDistributivity.scaleMat_neg _ _ _ _,
    matNeg_congr_matEq (matEq_symm hemb_sc.andE₂),
    matEq_symm (RationalMatrixDistributivity.matMul_neg_right _ _ _ _ _)])
  have hneg_e := ipra_chain matEq_trans [h1, hprod_eq, matNeg_congr_matEq h3]
  exact ipra_chain matEq_trans [
    matAdd_congr_matEq hneg_e (matEq_refl _ _ _),
    matAdd_comm _ _ p.d one,
    matAdd_neg_cancel _ p.d one]

private theorem rem_sq_eq_pred_mul_of_sum_zero {r m d₀ : PTm n}
    (hm : Γ ⊢[PRAAx] prime m)
    (hzero : Γ ⊢[PRAAx] rem (rem (r * r) m + rem d₀ m) m ≐ zero) :
    Γ ⊢[PRAAx] rem (r * r) m ≐ rem (pred m * d₀) m := by
  have hm1 : Γ ⊢[PRAAx] m ≐ succ (pred m) := Common.pos_of_one_le (le_of_lt hm.andE₁)
  have h1 := rem_add_congr_all (rem_idempotent hm1 (x := r * r)) (rem_idempotent hm1 (x := d₀))
  have hsum0 : Γ ⊢[PRAAx] rem (r * r + d₀) m ≐ zero := h1.eqSymm.eqTrans hzero
  have hsum_neg : Γ ⊢[PRAAx] rem ((r * r + d₀) + pred m * d₀) m ≐ rem (pred m * d₀) m :=
    (rem_add_congr_all (hsum0.eqTrans (rem_zero m).eqSymm) (.eqRefl _)).eqTrans
      (congrAp2 remF (zero_add _) (.eqRefl _))
  have halg : Γ ⊢[PRAAx] (r * r + d₀) + pred m * d₀ ≐ r * r + m * d₀ := by
    ipra_lc -𝔞 d₀ * natEq hm1
  exact (rem_add_mul (r * r) m d₀).eqSymm.eqTrans
    ((congrAp2 remF halg.eqSymm (.eqRefl _)).eqTrans hsum_neg)

private theorem kernelDegree_dvd_ctx {E e d D p T V : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hp : Γ ⊢[PRAAx] le one p)
    (it : Γ ⊢[PRAAx] integerRect T d one)
    (iv : Γ ⊢[PRAAx] integerRect V d one)
    (cols : Γ ⊢[PRAAx] columnsIn (idealKernel E (identityMat d) d V p)
      (idealKernel E (identityMat d) d T p) d d) :
    Γ ⊢[PRAAx] dvd (kernelDegree E (identityMat d) d V p) (kernelDegree E (identityMat d) d T p) := by
  have ia := order_ideal ord
  have kt := kernel_full ord ia it hp
  have kv := kernel_full ord ia iv hp
  have sub1 := (subideal_index kt kv cols).andE₂
  have sub2 := (subideal_index kt ia (kernel_data ord ia it hp).andE₂.andE₂).andE₂
  have sub3 := (subideal_index kv ia (kernel_data ord ia iv hp).andE₂.andE₂).andE₂
  have hmul : Γ ⊢[PRAAx] kernelDegree E (identityMat d) d V p *
      relativeIndex (idealKernel E (identityMat d) d V p) (idealKernel E (identityMat d) d T p) d ≐
      kernelDegree E (identityMat d) d T p :=
    Common.mul_cancel_eq (Common.pos_of_one_le ia.andE₂.andE₁)
      (ipra_chain [← mul_assoc _ _ _, congrMul sub3 (.eqRefl _), sub1, ← sub2])
  exact dvd_of_multiple (k := relativeIndex (idealKernel E (identityMat d) d V p)
    (idealKernel E (identityMat d) d T p) d) hmul.eqSymm

private theorem le_of_dvd_pos {k p : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hd : Γ ⊢[PRAAx] dvd k p) :
    Γ ⊢[PRAAx] le k p := by
  have hq : Γ ⊢[PRAAx] p ≐ k * quo p k :=
    (div_mod_eq p k).eqTrans ((congrAdd (.eqRefl _) hd).eqTrans (add_zero _))
  refine .orE (zero_or_succ (quo p k)) ?_ ?_
  · have h0 : ((quo p k ≐ zero) :: Γ) ⊢[PRAAx] p ≐ zero :=
      hq.wk.eqTrans ((congrMul (.eqRefl k) Prf.hyp0).eqTrans (mul_zero k))
    exact .botE _ (succ_ne_zero (hp.wk.eqSymm.eqTrans h0))
  · exact le_congr (Common.mul_one_right k) hq.wk.eqSymm
      (Common.mul_le_mul (le_refl k) (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _)))

private theorem eq_prime_of_dvd_of_two_le_ctx {k p : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le two k) (hd : Γ ⊢[PRAAx] dvd k p) :
    Γ ⊢[PRAAx] k ≐ p := by
  have hle : Γ ⊢[PRAAx] le k p :=
    le_of_dvd_pos (Common.pos_of_one_le (le_of_lt hp.andE₁)) hd
  have hall := Prf.allE k hp.andE₂
  simp only [Fm.subst_imp, subst_le, subst_lt, subst_neg, Fm.subst_eq, subst_ap2, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at hall
  refine .orE (lt_or_eq_of_le hle) ?_ Prf.hyp0
  exact .botE _ (.impE (.impE (.impE hall.wk hk.wk) Prf.hyp0) hd.wk)

private theorem kernelDegree_congr_mod {E A d T m₁ m₂ : PTm n}
    (h : Γ ⊢[PRAAx] m₁ ≐ m₂) :
    Γ ⊢[PRAAx] kernelDegree E A d T m₁ ≐ kernelDegree E A d T m₂ := by
  ipra_rw [← h] using [subst_kernelDegree]

private theorem eq_of_monus_one_eqb_zero {a b : PTm n}
    (h : Γ ⊢[PRAAx] monus one (eqb a b) ≐ zero) :
    Γ ⊢[PRAAx] a ≐ b := by
  refine .orE (BoundedReflection.eqb_cases a b) ?_ (eq_of_eqb Prf.hyp0)
  exact one_ne_zero _ (((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_zero one)).eqSymm.eqTrans h.wk)

private theorem kernelDegree_eq_of_cover_dvd {E A d T T' m mt : PTm n}
    (hpm : Γ ⊢[PRAAx] prime m)
    (hdeg_eq_i : Γ ⊢[PRAAx] kernelDegree E A d T m ≐ m)
    (ht_mod : Γ ⊢[PRAAx] mt ≐ m)
    (ht_deg_large : Γ ⊢[PRAAx] le two (kernelDegree E A d T' mt))
    (hdvd_t : Γ ⊢[PRAAx] dvd (kernelDegree E A d T' m) (kernelDegree E A d T m)) :
    Γ ⊢[PRAAx] kernelDegree E A d T' mt ≐ mt := by
  have hcongr : Γ ⊢[PRAAx] kernelDegree E A d T' mt ≐ kernelDegree E A d T' m :=
    kernelDegree_congr_mod ht_mod
  have hlarge_m : Γ ⊢[PRAAx] le two (kernelDegree E A d T' m) :=
    le_congr (.eqRefl two) hcongr ht_deg_large
  have hdvd_m : Γ ⊢[PRAAx] dvd (kernelDegree E A d T' m) m :=
    dvd_congr hdeg_eq_i hdvd_t
  have heq_m := eq_prime_of_dvd_of_two_le_ctx hpm hlarge_m hdvd_m
  exact hcongr.eqTrans (heq_m.eqTrans ht_mod.eqSymm)

private theorem modulus_eq_of_degreeTail_eq {di dj mi mj : PTm n}
    (hmatch : Γ ⊢[PRAAx] monus dj two ≐ monus di two)
    (hi : Γ ⊢[PRAAx] le two di) (hj : Γ ⊢[PRAAx] le two dj)
    (ei : Γ ⊢[PRAAx] di ≐ mi) (ej : Γ ⊢[PRAAx] dj ≐ mj) :
    Γ ⊢[PRAAx] mi ≐ mj :=
  ei.eqSymm.eqTrans (((eq_add_of_le hi).eqTrans
    ((congrAdd (.eqRefl two) hmatch.eqSymm).eqTrans (eq_add_of_le hj).eqSymm)).eqTrans ej)

end PureHelpers

section QuadraticFlip

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- From `prime d` and `d + 1 = 4c`, deduce both `par d = 1` and `par (half d) = 1`. -/
theorem disc_parities_three {c d : PTm n}
    (_hd : Γ ⊢[PRAAx] prime d)
    (disc : Γ ⊢[PRAAx] d + one ≐ two * two * c) :
    Γ ⊢[PRAAx] (par d ≐ one) ⋏ (par (half d) ≐ one) := by
  have hc : Γ ⊢[PRAAx] c ≐ succ (pred c) := by
    refine .orE (zero_or_succ c) ?_ Prf.hyp0
    have h0 : ((c ≐ zero) :: Γ) ⊢[PRAAx] d + one ≐ zero :=
      disc.wk.eqTrans ((congrMul (.eqRefl (two * two)) Prf.hyp0).eqTrans (mul_zero _))
    exact .botE _ (succ_ne_zero ((succ_eq_add_one d).eqTrans h0))
  have e : Γ ⊢[PRAAx] d ≐ two * (two * pred c + one) + one := by
    ipra_lc natEq disc + 𝔞 (two * two) * natEq hc
  exact .andI ((congrAp1 parF e).eqTrans (par_double_succ _))
    ((congrAp1 parF ((congrAp1 halfF e).eqTrans (half_double_succ _))).eqTrans (par_double_succ _))

/-- For odd primes `d < m` with `d ≡ 3 (mod 4)`, `rb m (pred m * d) = 1` implies
`rb d m = 1` unconditionally in BOTH cases `m ≡ 1 (mod 4)` and `m ≡ 3 (mod 4)`. -/
theorem rb_flip_of_neg_mul_one {d m : PTm n}
    (hd : Γ ⊢[PRAAx] prime d)
    (hoddd : Γ ⊢[PRAAx] par d ≐ one)
    (hhalfd : Γ ⊢[PRAAx] par (half d) ≐ one)
    (hm : Γ ⊢[PRAAx] prime m)
    (hdm : Γ ⊢[PRAAx] lt d m)
    (hneg : Γ ⊢[PRAAx] rb m (pred m * d) ≐ one) :
    Γ ⊢[PRAAx] rb d m ≐ one := by
  have hgt2 : Γ ⊢[PRAAx] lt two m := lt_of_le_of_lt hd.andE₁ hdm
  have hne2 : Γ ⊢[PRAAx] neg (m ≐ two) :=
    .impI (lt_irrefl two _ (lt_congr (.eqRefl two) Prf.hyp0 hgt2.wk))
  have hoddm : Γ ⊢[PRAAx] par m ≐ one := odd_of_prime_ne_two hm hne2
  have hne : Γ ⊢[PRAAx] neg (m ≐ d) :=
    .impI (lt_irrefl d _ (lt_congr (.eqRefl d) Prf.hyp0 hdm.wk))
  have hp1 : Γ ⊢[PRAAx] m ≐ succ (pred m) := Common.pos_of_one_le (le_of_lt hm.andE₁)
  have hd1 : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.pos_of_one_le (le_of_lt hd.andE₁)
  have hpm1 : Γ ⊢[PRAAx] pred m ≐ succ (pred (pred m)) := pred_pos (le_of_lt hgt2)
  have hca : Γ ⊢[PRAAx] gcd m (pred m) ≐ one :=
    gcd_comm_one hp1 (unit_of_lt hm hpm1 (Common.pred_lt hp1))
  have hcb : Γ ⊢[PRAAx] gcd m d ≐ one :=
    gcd_comm_one hp1 (unit_of_lt hm hd1 hdm)
  have hmul := rb_mul hm hoddm hpm1 hd1 hca hcb
  have heq_rb : Γ ⊢[PRAAx] rb m (pred m) ≐ rb m d :=
    eq_of_eqb (hmul.eqSymm.eqTrans hneg)
  have hsign : Γ ⊢[PRAAx] signBit m d ≐ par (half m) :=
    ((sign_eq m d).eqTrans (congrMonus (.eqRefl one) heq_rb.eqSymm)).eqTrans
      ((sign_eq m (pred m)).eqSymm.eqTrans (minus_one_law hm hoddm))
  have A : Γ ⊢[PRAAx] assumptions m d :=
    .andI hm (.andI hd (.andI hoddm (.andI hoddd hne)))
  refine .orE (par_cases (half m)) ?_ ?_
  · have hrec := qr_equal_left A.wk Prf.hyp0
    have hs0 : ((par (half m) ≐ zero) :: Γ) ⊢[PRAAx] signBit d m ≐ zero :=
      hrec.eqSymm.eqTrans (hsign.wk.eqTrans Prf.hyp0)
    exact rb_of_sign_zero hs0
  · have hrec := qr_opposite A.wk Prf.hyp0 hhalfd.wk
    have hsum : ((par (half m) ≐ one) :: Γ) ⊢[PRAAx] one + signBit d m ≐ one :=
      (congrAdd (hsign.wk.eqTrans Prf.hyp0) (.eqRefl _)).eqSymm.eqTrans hrec
    have hs0 : ((par (half m) ≐ one) :: Γ) ⊢[PRAAx] signBit d m ≐ zero := by
      ipra_lc natEq hsum
    exact rb_of_sign_zero hs0

/-- Evaluating a supported `NegSquareWitness` (`J² + d₀·e = 0`) at a degree-1 prime kernel
of `p.enlarged` over prime `m` yields `rb m (pred m * d₀) = 1`. -/
theorem rb_neg_mul_one_of_negSquareWitness {D : PRAModel} {x : D.V}
    (p : OrderProgram) {T m d₀ : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (k : PrimeKernel D x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory D x)
    (hw : Supported (theory D x) (fun Γ => NegSquareWitness Γ p.E p.e p.d d₀)) :
    (rb m (pred m * d₀) ≐ one) ∈ theory D x := by
  obtain ⟨Γ₀, u₀, J, hJi, hJsq⟩ := hw.obtain_context
  have iJ : integerRect J p.d one ∈ theory D x := of_derivation u₀ hJi
  have sqJ : matEq (matAdd (algMul p.E p.d J J) (scaleMat (natCode d₀) p.e p.d one) p.d one)
      (zeroMat p.d one) p.d one ∈ theory D x := of_derivation u₀ hJsq
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory D x := by
    ipra_derive [ord]; exact OrderProgram.enlarged_data (p := p) ord
  have iJe : integerRect (embedOver p J) p.d one ∈ theory D x := by
    ipra_derive [ord, iJ]; exact (embedOver_spec ord iJ).andE₁
  have hsq_e : matEq (matAdd (algMul p.enlarged.E p.d (embedOver p J) (embedOver p J))
      (scaleMat (natCode d₀) p.enlarged.e p.d one) p.d one)
      (zeroMat p.d one) p.d one ∈ theory D x := by
    ipra_derive [ord, iJ, sqJ]; exact embedOver_negSquare ord iJ sqJ
  let Je := embedOver p J
  let r := kernelEval p.enlarged.E p.enlarged.e p.d T m Je
  have hlt := (kernelEval_spec ordE hm k hdeg iJe).1
  have hmul := kernelEval_mul ordE hm k hdeg iJe iJe
  have hsc := kernelEval_natScalar d₀ ordE hm k hdeg
  have iJJ : integerRect (algMul p.enlarged.E p.d Je Je) p.d one ∈ theory D x := by
    ipra_derive [ordE, iJe]; exact integer_product ordE.andE₂.andE₁ iJe iJe
  have iSc : integerRect (scaleMat (natCode d₀) p.enlarged.e p.d one) p.d one ∈ theory D x := by
    ipra_derive [ordE]; exact integer_scale d₀ ordE.andE₂.andE₂.andE₁
  have hadd := kernelEval_add ordE hm k hdeg iJJ iSc
  have hzero : (kernelEval p.enlarged.E p.enlarged.e p.d T m
      (matAdd (algMul p.enlarged.E p.d Je Je) (scaleMat (natCode d₀) p.enlarged.e p.d one) p.d one) ≐
      zero) ∈ theory D x := by
    have h := kernelEval_eq_rem_of_code ordE hm k hdeg
      (by ipra_derive [iJJ, iSc]; exact integer_add iJJ iSc)
      (s := zero)
      (by
        ipra_derive [ordE, hm, it := k.integral, iJJ, iSc, hsq_e]
        have hK := kernel_full ordE (order_ideal ordE) it (le_of_lt hm.andE₁)
        exact code_congr_matEq_qsp hK.andE₁ hK.andE₂.andE₁ ordE.andE₂.andE₂.andE₂.andE₂
          (integer_add iJJ iSc) (integer_scale zero ordE.andE₂.andE₂.andE₁)
          (matEq_trans hsq_e (matEq_symm (nat_scale_zero_qsp _ _ _))))
    ipra_derive [h]; exact h.eqTrans (rem_zero m)
  have hsum0 : (rem (rem (r * r) m + rem d₀ m) m ≐ zero) ∈ theory D x := by
    ipra_derive [hzero, hadd, hmul, hsc]
    exact (congrAp2 remF (congrAdd hmul.eqSymm hsc.eqSymm) (.eqRefl m)).eqTrans
      (hadd.eqSymm.eqTrans hzero)
  have hrr : (rem (r * r) m ≐ rem (pred m * d₀) m) ∈ theory D x := by
    ipra_derive [hm, hsum0]; exact rem_sq_eq_pred_mul_of_sum_zero hm hsum0
  ipra_derive [hlt, hrr]
  refine .orE (BoundedReflection.ex_cases sqB m (pairT m (pred m * d₀))) ?_ Prf.hyp0
  exact .botE _ ((sq_search_no_root Prf.hyp0 hlt.wk).impE hrr.wk)

/-- Unconditional Legendre symbol `(m/d) = 1` (`rb d m = 1`) for every odd prime `m > d`
when `d` is prime, `d + 1 = 4c`, and `p` carries a supported `NegSquareWitness` for `d`. -/
theorem rb_d_one_of_negSquareWitness {D : PRAModel} {x : D.V}
    (p : OrderProgram) {T m c d : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory D x)
    (hd : prime d ∈ theory D x)
    (disc : (d + one ≐ two * two * c) ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (hdm : lt d m ∈ theory D x)
    (k : PrimeKernel D x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory D x)
    (hw : Supported (theory D x) (fun Γ => NegSquareWitness Γ p.E p.e p.d d)) :
    (rb d m ≐ one) ∈ theory D x := by
  have hneg := rb_neg_mul_one_of_negSquareWitness p ord hm k hdeg hw
  ipra_derive [hd, disc, hm, hdm, hneg]
  have hp := disc_parities_three hd disc
  exact rb_flip_of_neg_mul_one hd hp.andE₁ hp.andE₂ hm hdm hneg

/-- Unconditional upgrade of `ClassTablePrimeKernelSelection.quadratic_ordered_step_zero`:
drops `hodd`, `hcop`, and `hleg`, requiring only `le (two + d) m` on the ordered degree-1
prime kernel row. -/
theorem quadratic_ordered_step_zero_of_gt
    {M : PRAModel} {x : M.V} {c d r L B t : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x)
    (ht : lt t ((upperTable
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.E
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.e
      two
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.D
      r L).orderedCount B one) ∈ theory M x)
    (hgt : le (two + d) (((upperTable
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.E
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.e
      two
      (traceToOrderProgram (RationalQuadratic.certificate c d) c).enlarged.D
      r L).orderedRows B).modulus t) ∈ theory M x) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    let b := upperTable p.enlarged.E p.enlarged.e two p.enlarged.D r L
    let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    ((b.tagImage F G).label ((b.orderedRows B).withPartners.step t b.principal) ≐ zero)
      ∈ theory M x := by
  intro p k ν b F G
  have hodd : (par d ≐ one) ∈ theory M x := by
    ipra_derive [hd, disc]; exact (disc_parities_three hd disc).andE₁
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [disc]; exact quadraticCertificate_orderData disc
  have hdpos : le one d ∈ theory M x := by
    ipra_derive [hd]; exact le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  have hdk : dvd d k ∈ theory M x :=
    of_derivation .nil (dvd_of_multiple (k := classDenominator two p.enlarged.D) (.eqRefl _))
  refine orderProgram_ordered_step_zero (p := p) (q := seedOrderProgram) (F₀ := legendreNormTag d)
    (ν := ν) (n' := two) (k := k) hord pres
    ((quadratic_relativeNorm M x disc).product_congruence
      (quadratic_enlarged_normTag M x hd hodd disc) pres hdk) ht ?_
  intro T W R m H' A U L' hkern hpair hpm hdeg hm_eq
  have hdm : lt d m ∈ theory M x := by
    ipra_derive [hgt, hm_eq]
    exact lt_of_lt_of_le (lt_two_add d) (le_congr (.eqRefl _) hm_eq.eqSymm hgt)
  have hcopm : (gcd d m ≐ one) ∈ theory M x := by
    ipra_derive [hd, hpm, hdm]; exact coprime_of_prime_lt hd hpm hdm
  have hw : Supported (theory M x) (fun Γ => NegSquareWitness Γ p.E p.e p.d d) :=
    (Supported.fact disc).map fun disc' => NegSquareWitness.quadratic disc'
  have hlegm : (rb d m ≐ one) ∈ theory M x :=
    rb_d_one_of_negSquareWitness p hord hd disc hpm hdm hkern hdeg hw
  have hpdeg : prime (kernelDegree p.enlarged.E (identityMat two) two T m) ∈ theory M x := by
    ipra_derive [hpm, hdeg]
    exact AnalyticNumberTheory.Valuation.prime_congr hdeg.eqSymm hpm
  have hcopdeg : (gcd d (kernelDegree p.enlarged.E (identityMat two) two T m) ≐ one) ∈ theory M x := by
    ipra_derive [hcopm, hdeg]
    exact (Gcd.congrGcd (.eqRefl d) hdeg).eqTrans hcopm
  have hlegdeg : (rb d (kernelDegree p.enlarged.E (identityMat two) two T m) ≐ one) ∈ theory M x := by
    ipra_derive [hlegm, hdeg]
    exact (congrMonus (.eqRefl one) (congrAp2 _ (.eqRefl d) (congrPairT (.eqRefl d) hdeg))).eqTrans hlegm
  exact quadratic_prime_kernel_zero M x hd hodd disc hpair hpdeg hcopdeg hlegdeg

end QuadraticFlip

-- ============================================================================
-- Section 2: `KernelLE` degree divisibility and self-`SelectedProjection`
-- ============================================================================

section SelfSelectedProjection

/-- Any divisor `k ≥ 2` of a prime `p` equals `p`. -/
theorem eq_prime_of_dvd_of_two_le {n : ℕ} {Γ : List (Fm PTm n)} {k p : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le two k) (hd : Γ ⊢[PRAAx] dvd k p) :
    Γ ⊢[PRAAx] k ≐ p :=
  eq_prime_of_dvd_of_two_le_ctx hp hk hd

/-- Kernel containment `KernelLE M x E d p T V` reverses divisibility of `kernelDegree`. -/
theorem kernelDegree_dvd_of_kernelLE {M : PRAModel} {x : M.V} {E e d D p T V : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (hp : le one p ∈ theory M x)
    (it : integerRect T d one ∈ theory M x)
    (iv : integerRect V d one ∈ theory M x)
    (inc : KernelLE M x E d p T V) :
    dvd (kernelDegree E (identityMat d) d V p) (kernelDegree E (identityMat d) d T p) ∈ theory M x := by
  have cols : columnsIn (idealKernel E (identityMat d) d V p)
      (idealKernel E (identityMat d) d T p) d d ∈ theory M x :=
    (kernelLE_iff ord hp it iv).mp inc
  ipra_derive [ord, hp, it, iv, cols]
  exact kernelDegree_dvd_ctx ord hp it iv cols

/-- Search predicate testing whether target row `var 0` has the same `degreeTail` as source row
`fstT (var 1)` at parameter `sndT (var 1)`. Returns `0` on match. -/
def degreeMatchBody (U₀ V₀ : PTm 2) : PTm 2 :=
  monus one (eqb (Syn.subst ![var 0, sndT (var 1)] U₀) (Syn.subst ![fstT (var 1), sndT (var 1)] V₀))

/-- Bounded search returning the least target index `j < N` with matching `degreeTail`,
or `N` if none exists. -/
def degreeMatchMap (U₀ V₀ : PTm 2) (N : PTm 1) : PTm 2 :=
  Search.mu (degreeMatchBody U₀ V₀) (inst1 N (var 1)) (pairT (var 0) (var 1))

private theorem inst2_degreeMatchBody {n : ℕ} (U₀ V₀ : PTm 2) (j i z : PTm n) :
    inst2 (degreeMatchBody U₀ V₀) j (pairT i z) =
      monus one (eqb (inst2 U₀ j (sndT (pairT i z))) (inst2 V₀ (fstT (pairT i z)) (sndT (pairT i z)))) := by
  simp only [degreeMatchBody, inst2, PTm.subst_monus, subst_eqb,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_subst]
  congr 2
  · congr 1; funext k; fin_cases k <;> simp
  · congr 1; funext k; fin_cases k <;> simp

private theorem degreeMatchBody_zero_iff {M : PRAModel} {x : M.V}
    (U₀ V₀ : PTm 2) (j i : PTm 1) :
    (inst2 (degreeMatchBody U₀ V₀) j (pairT i (var 0)) ≐ zero) ∈ theory M x ↔
      (inst2 U₀ j (var 0) ≐ inst2 V₀ i (var 0)) ∈ theory M x := by
  rw [inst2_degreeMatchBody]
  constructor
  · intro h
    ipra_derive [h]
    exact (congrInst2 U₀ (.eqRefl j) (snd_pair i (var 0))).eqSymm.eqTrans
      ((eq_of_monus_one_eqb_zero h).eqTrans (congrInst2 V₀ (fst_pair i (var 0)) (snd_pair i (var 0))))
  · intro h
    ipra_derive [h]
    have heq := (congrInst2 U₀ (.eqRefl j) (snd_pair i (var 0))).eqTrans
      (h.eqTrans (congrInst2 V₀ (fst_pair i (var 0)) (snd_pair i (var 0))).eqSymm)
    exact (congrMonus (.eqRefl one) (eqb_of_eq heq)).eqTrans (monus_self one)

private theorem inst2_degreeMatchMap (U₀ V₀ : PTm 2) (N i : PTm 1) :
    inst2 (degreeMatchMap U₀ V₀ N) i (var 0) =
      Search.mu (degreeMatchBody U₀ V₀) N (pairT i (var 0)) := by
  simp only [degreeMatchMap, inst2, Search.mu, subst_ap2, subst_inst1, subst_pairT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, inst1_var]

/-- Selection predicate returning `0` iff `two + B ≤ m(t, z)`. -/
def modulusFilter (B : PTm 1) (rows : ClassTable) : PTm 2 :=
  monus (inst1 (two + B) (var 1)) rows.m

private theorem selected_modulusFilter_iff {M : PRAModel} {x : M.V}
    (B : PTm 1) (rows : ClassTable) (t : PTm 1) :
    WeightedSelection.selected M x (modulusFilter B rows) t (var 0) ↔
      le (two + B) (rows.modulus t) ∈ theory M x := by
  unfold WeightedSelection.selected modulusFilter ClassTable.modulus
  simp only [inst2, PTm.subst_monus, subst_inst1, Syn.subst_var,
    Matrix.cons_val_one, Matrix.cons_val_zero, inst1_var]
  rfl

/-- Atomic-parameter `WeightedSelection.Projects` construction between `lowerTable` and any
covering `ClassTable` over the same maximal order `(E, e, d, D)` with `H ≤ vb`. Keeping
all parameters atomic avoids unfolding `sieveCutoff`, `comparisonCut`, or `OrderProgram.enlarged`. -/
theorem classTable_self_degree_projects
    {M : PRAModel} {x : M.V} {E e d D Cb vb H B : PTm 1}
    (ord : orderData E e d D ∈ theory M x)
    (hmb_a : (lowerTable E e d D H).MaximalBelow M x)
    (hmb_b : (⟨E, e, d, D, identityMat d, Cb, vb, zero, zero, zero⟩ : ClassTable).MaximalBelow M x)
    (cap_b : le (tableFactor e d D) Cb ∈ theory M x)
    (hrange : le H vb ∈ theory M x) :
    let a : ClassTable := lowerTable E e d D H
    let b : ClassTable := ⟨E, e, d, D, identityMat d, Cb, vb, zero, zero, zero⟩
    WeightedSelection.Projects M x
      (a.orderedRows a.v).degreeTail (modulusFilter B (a.orderedRows a.v))
      (b.orderedRows H).degreeTail (modulusFilter B (b.orderedRows H))
      (degreeMatchMap (b.orderedRows H).degreeTail (a.orderedRows a.v).degreeTail (b.orderedCount H one))
      (a.orderedCount a.v one) (b.orderedCount H one) d := by
  intro a b
  let I := a.orderedCount a.v one
  let N := b.orderedCount H one
  let V₀ := (a.orderedRows a.v).degreeTail
  let U₀ := (b.orderedRows H).degreeTail
  let W := modulusFilter B (b.orderedRows H)
  let g := degreeMatchMap U₀ V₀ N
  have hideal : fullIdeal E (identityMat d) d ∈ theory M x :=
    ipra_fact [o := ord] => order_ideal o
  have hcap_a : le (tableFactor e d D) a.C ∈ theory M x :=
    of_derivation .nil (le_refl _)
  have hlist_a := ordered_list (b := a) ord a.v
  have hlist_b := ordered_list (b := b) ord H
  have hvalid_a := ordered_valid (b := a) ord hideal hcap_a hmb_a a.v
  have hvalid_b := ordered_valid (b := b) ord hideal cap_b hmb_b H
  have hcover_b := ordered_cover (b := b) ord H
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    change le (inst2 (degreeMatchMap U₀ V₀ N) i (var 0)) N ∈ theory M x
    rw [inst2_degreeMatchMap]
    exact of_derivation .nil (Search.search_spec N zero (pairT i (var 0))).andE₁
  · intro i hi hsel
    have hmod_i : le (two + B) ((a.orderedRows a.v).modulus i) ∈ theory M x :=
      (selected_modulusFilter_iff B (a.orderedRows a.v) i).mp hsel
    have hi2 : lt i (a.orderedCount a.v two) ∈ theory M x :=
      ipra_fact [hi, c := ordered_cut a a.v] => lt_of_lt_of_le hi c
    have hi3 : lt i (a.orderedCount a.v (succ two)) ∈ theory M x := ordered_inside hi2
    have hfirst_i := (ordered_first_iff (b := a) ord hi3).mp hi
    have hdeg_le_H : le ((a.orderedRows a.v).degree i) H ∈ theory M x := hfirst_i.1
    have hdeg_eq_i : ((a.orderedRows a.v).degree i ≐ (a.orderedRows a.v).modulus i) ∈ theory M x :=
      hfirst_i.2.1
    let m := (a.orderedRows a.v).modulus i
    let Ti := (a.orderedRows a.v).left i
    have hpm : prime m ∈ theory M x := hlist_a.modulus i hi3
    have hki : PrimeKernel M x E d m Ti := hlist_a.kernel i hi3
    have hm_le_H : le m H ∈ theory M x :=
      ipra_fact [hdeg_le_H, hdeg_eq_i] => le_congr hdeg_eq_i (.eqRefl H) hdeg_le_H
    have hm_le_vb : le m vb ∈ theory M x :=
      ipra_fact [hm_le_H, hrange] => le_trans hm_le_H hrange
    obtain ⟨t, ht3, ht_mod, hinc⟩ := hcover_b m Ti hpm hm_le_vb hki
    have hkt := hlist_b.kernel t ht3
    have ht_deg_large : le two ((b.orderedRows H).degree t) ∈ theory M x :=
      hlist_b.degree_large hvalid_b ht3
    have hm_pos : le one m ∈ theory M x :=
      ipra_fact [hpm] => le_of_lt hpm.andE₁
    have hdvd_t := kernelDegree_dvd_of_kernelLE ord hm_pos hki.integral hkt.integral hinc
    have hdeg_t_eq_mod : ((b.orderedRows H).degree t ≐ (b.orderedRows H).modulus t) ∈ theory M x := by
      ipra_derive [hpm, hdeg_eq_i, ht_mod, ht_deg_large, hdvd_t]
      exact kernelDegree_eq_of_cover_dvd hpm hdeg_eq_i ht_mod ht_deg_large hdvd_t
    have hdeg_t_le_H : le ((b.orderedRows H).degree t) H ∈ theory M x := by
      ipra_derive [hdeg_t_eq_mod, ht_mod, hm_le_H]
      exact le_congr (hdeg_t_eq_mod.eqTrans ht_mod).eqSymm (.eqRefl H) hm_le_H
    have hdeg_t_le_vb : le ((b.orderedRows H).degree t) b.v ∈ theory M x :=
      ipra_fact [hdeg_t_le_H, hrange] => le_trans hdeg_t_le_H hrange
    have ht_lt_N : lt t N ∈ theory M x :=
      (ordered_first_iff (b := b) ord ht3).mpr ⟨hdeg_t_le_vb, hdeg_t_eq_mod, hdeg_t_le_H⟩
    have hmatch_t : (inst2 U₀ t (var 0) ≐ inst2 V₀ i (var 0)) ∈ theory M x := by
      show (inst2 (b.orderedRows H).degreeTail t (var 0) ≐
        inst2 (a.orderedRows a.v).degreeTail i (var 0)) ∈ theory M x
      rw [degreeTail_at, degreeTail_at]
      ipra_derive [hdeg_t_eq_mod, ht_mod, hdeg_eq_i]
      exact congrMonus (hdeg_t_eq_mod.eqTrans (ht_mod.eqTrans hdeg_eq_i.eqSymm)) (.eqRefl two)
    have hbody_t : (inst2 (degreeMatchBody U₀ V₀) t (pairT i (var 0)) ≐ zero) ∈ theory M x :=
      (degreeMatchBody_zero_iff U₀ V₀ t i).mpr hmatch_t
    have hfound := ipra_fact [hbody_t, ht_lt_N] => Search.search_found hbody_t ht_lt_N
    have hfound_lt : lt (inst2 g i (var 0)) N ∈ theory M x := by
      change lt (inst2 (degreeMatchMap U₀ V₀ N) i (var 0)) N ∈ theory M x
      rw [inst2_degreeMatchMap]; exact ipra_fact [hfound] => hfound.andE₁
    have hfound_body : (inst2 (degreeMatchBody U₀ V₀) (inst2 g i (var 0)) (pairT i (var 0)) ≐ zero)
        ∈ theory M x := by
      change (inst2 (degreeMatchBody U₀ V₀) (inst2 (degreeMatchMap U₀ V₀ N) i (var 0))
        (pairT i (var 0)) ≐ zero) ∈ theory M x
      rw [inst2_degreeMatchMap]; exact ipra_fact [hfound] => hfound.andE₂.andE₁
    have hmatch_g : (inst2 U₀ (inst2 g i (var 0)) (var 0) ≐ inst2 V₀ i (var 0)) ∈ theory M x :=
      (degreeMatchBody_zero_iff U₀ V₀ (inst2 g i (var 0)) i).mp hfound_body
    let j := inst2 g i (var 0)
    have hj2 : lt j (b.orderedCount H two) ∈ theory M x :=
      ipra_fact [hfound_lt, c := ordered_cut b H] => lt_of_lt_of_le hfound_lt c
    have hj3 : lt j (b.orderedCount H (succ two)) ∈ theory M x := ordered_inside hj2
    have hdeg_j_eq : ((b.orderedRows H).degree j ≐ (b.orderedRows H).modulus j) ∈ theory M x :=
      ((ordered_first_iff (b := b) ord hj3).mp hfound_lt).2.1
    have hdeg_j_large : le two ((b.orderedRows H).degree j) ∈ theory M x :=
      hlist_b.degree_large hvalid_b hj3
    have hdeg_i_large : le two ((a.orderedRows a.v).degree i) ∈ theory M x :=
      hlist_a.degree_large hvalid_a hi3
    have hmod_eq_ij : ((a.orderedRows a.v).modulus i ≐ (b.orderedRows H).modulus j) ∈ theory M x := by
      change (inst2 (b.orderedRows H).degreeTail j (var 0) ≐
        inst2 (a.orderedRows a.v).degreeTail i (var 0)) ∈ theory M x at hmatch_g
      rw [degreeTail_at, degreeTail_at] at hmatch_g
      ipra_derive [hmatch_g, hdeg_i_large, hdeg_j_large, hdeg_eq_i, hdeg_j_eq]
      exact modulus_eq_of_degreeTail_eq hmatch_g hdeg_i_large hdeg_j_large hdeg_eq_i hdeg_j_eq
    have hsel_j : WeightedSelection.selected M x W j (var 0) :=
      (selected_modulusFilter_iff B (b.orderedRows H) j).mpr
        (ipra_fact [hmod_i, hmod_eq_ij] => le_congr (.eqRefl _) hmod_eq_ij hmod_i)
    exact ⟨hfound_lt, hsel_j, ipra_fact [hmatch_g] => hmatch_g.eqSymm⟩
  · intro j hj _
    have inc : ∀ i, lt i I ∈ theory M x → (inst2 g i (var 0) ≐ j) ∈ theory M x →
        (inst2 V₀ i (var 0) ≐ inst2 U₀ j (var 0)) ∈ theory M x := by
      intro i _ hgi
      have hlt_g : lt (inst2 (degreeMatchMap U₀ V₀ N) i (var 0)) N ∈ theory M x :=
        ipra_fact [hgi, hj] => lt_congr hgi.eqSymm (.eqRefl N) hj
      rw [inst2_degreeMatchMap] at hlt_g
      have hbody := ipra_fact [hlt_g] =>
        .impE (Search.search_spec N zero (pairT i (var 0))).andE₂.andE₁ hlt_g
      have hmatch := (degreeMatchBody_zero_iff U₀ V₀
        (Search.mu (degreeMatchBody U₀ V₀) N (pairT i (var 0))) i).mp hbody
      have hgi' : (Search.mu (degreeMatchBody U₀ V₀) N (pairT i (var 0)) ≐ j) ∈ theory M x := by
        change (inst2 (degreeMatchMap U₀ V₀ N) i (var 0) ≐ j) ∈ theory M x at hgi
        rwa [inst2_degreeMatchMap] at hgi
      exact ipra_fact [hmatch, hgi'] => hmatch.eqSymm.eqTrans (congrInst2 U₀ hgi' (.eqRefl _))
    have hcut_a : le I (a.orderedCount a.v (succ two)) ∈ theory M x :=
      ipra_fact [c1 := ordered_cut a a.v, c2 := ordered_length a a.v] => le_trans c1 c2
    have hcnt1 := count_le_of_inclusion inc
    have hcnt2 := hlist_a.degree_count hvalid_a hcut_a (inst2 U₀ j (var 0))
    exact ipra_fact [hcnt1, hcnt2] => le_trans hcnt1 hcnt2

/-- Opaque-`OrderProgram` construction of self-`SelectedProjection` (`q = p`, `n = p.d`)
from a zero-label proof on every selected ordered degree-1 row of `upperTable`. -/
theorem orderProgram_self_selectedProjection
    {M : PRAModel} {x : M.V} (p : OrderProgram) {F G : PTm 2} {B : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hstep :
      let u := p.enlarged
      let L := p.comparisonCut p F G B p.d
      let H := pw two L
      let b := upperTable u.E u.e u.d u.D (u.tagImage F G).card L
      ∀ t, lt t (b.orderedCount H one) ∈ theory M x →
        le (two + B) ((b.orderedRows H).modulus t) ∈ theory M x →
        ((b.tagImage F G).label ((b.orderedRows H).withPartners.step t b.principal) ≐ zero)
          ∈ theory M x) :
    p.SelectedProjection p M x F G B p.d := by
  let u := p.enlarged
  let L := p.comparisonCut p F G B p.d
  let H := pw two L
  let a := lowerTable u.E u.e u.d u.D H
  let r := (u.tagImage F G).card
  let b := upperTable u.E u.e u.d u.D r L
  have hmax := OrderProgram.enlarged_maximal (p := p) ord
  have cap_b := (euler_capacity (M := M) (x := x) u.E u.e u.d u.D (identityMat u.d) r L
    (classSurfaceCost u.e u.d u.D)).1
  have hrange := euler_range hmax.data (identityMat u.d) r L (classSurfaceCost u.e u.d u.D)
  refine ⟨modulusFilter B (a.orderedRows a.v),
          modulusFilter B (b.orderedRows H),
          degreeMatchMap (b.orderedRows H).degreeTail (a.orderedRows a.v).degreeTail (b.orderedCount H one),
          fun t _ hmod => (selected_modulusFilter_iff B (a.orderedRows a.v) t).mpr hmod,
          fun t _ ht hsel => hstep t ht ((selected_modulusFilter_iff B (b.orderedRows H) t).mp hsel),
          classTable_self_degree_projects hmax.data (maximal_of_all (b := a) hmax.test)
            (maximal_of_all (b := b) hmax.test) cap_b hrange⟩

/-- Opaque-`OrderProgram` self-`tagImage` cardinality upper bound from selected zero labels. -/
theorem orderProgram_self_tagImage_card_le
    {M : PRAModel} {x : M.V} (p : OrderProgram) {F G : PTm 2} {B k : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (cong : (p.enlarged.tagImage F G).ProductCongruence M x k)
    (hstep :
      let u := p.enlarged
      let L := p.comparisonCut p F G B p.d
      let H := pw two L
      let b := upperTable u.E u.e u.d u.D (u.tagImage F G).card L
      ∀ t, lt t (b.orderedCount H one) ∈ theory M x →
        le (two + B) ((b.orderedRows H).modulus t) ∈ theory M x →
        ((b.tagImage F G).label ((b.orderedRows H).withPartners.step t b.principal) ≐ zero)
          ∈ theory M x) :
    le (p.enlarged.tagImage F G).card p.d ∈ theory M x :=
  (orderProgram_self_selectedProjection p ord hstep).card_le ord ord pres cong

/-- Opaque-`OrderProgram` self-`orbitQuotient` cardinality upper bound from selected zero labels. -/
theorem orderProgram_self_quotient_card_le
    {M : PRAModel} {x : M.V} (p s : OrderProgram) {G : PTm 2} {B r k : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (g : ClassHom M x s p.enlarged r k G)
    (hstep :
      let u := p.enlarged
      let F := orbitReader s u G k
      let L := p.comparisonCut p F zero B p.d
      let H := pw two L
      let b := upperTable u.E u.e u.d u.D (u.tagImage F zero).card L
      ∀ t, lt t (b.orderedCount H one) ∈ theory M x →
        le (two + B) ((b.orderedRows H).modulus t) ∈ theory M x →
        ((b.tagImage F zero).label ((b.orderedRows H).withPartners.step t b.principal) ≐ zero)
          ∈ theory M x) :
    le (orbitQuotient s p.enlarged G k).card p.d ∈ theory M x :=
  (orderProgram_self_selectedProjection p ord hstep).quotient_le ord ord g

/-- Opaque-`OrderProgram` bridge combining `orderProgram_self_selectedProjection` and
`orderProgram_ordered_step_zero` for `normTags` without exposing `upperTable` or `sieveCutoff`. -/
theorem orderProgram_normTags_self_selectedProjection
    {M : PRAModel} {x : M.V} (p q : OrderProgram)
    {F₀ ν : PTm 2} {n' k B : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (cong : (p.enlarged.normTags q.enlarged F₀ ν n' k).ProductCongruence M x k)
    (hzero : ∀ {T W R m H' A U L' : PTm 1},
      PrimeKernel M x p.enlarged.E p.d m T →
      kernelPair p.enlarged.E p.enlarged.e p.d T W R m H' A U L' ∈ theory M x →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x →
      le (two + B) m ∈ theory M x →
      ((p.enlarged.normTags q.enlarged F₀ ν n' k).label
        ((p.enlarged.normTags q.enlarged F₀ ν n' k).shifted T m
          (p.enlarged.normTags q.enlarged F₀ ν n' k).principal) ≐ zero) ∈ theory M x) :
    p.SelectedProjection p M x
      (classResidueTag p.enlarged.E p.enlarged.e p.d p.enlarged.D k F₀)
      (normReader p.enlarged q.enlarged ν n' k) B p.d := by
  refine orderProgram_self_selectedProjection p ord ?_
  intro u L H b t ht hmod
  refine orderProgram_ordered_step_zero (p := p) (q := q) (F₀ := F₀) (ν := ν) (n' := n') (k := k)
    ord pres cong ht ?_
  intro T W R m H' A U L' hkern hpair hpm hdeg hm_eq
  have hm_ge : le (two + B) m ∈ theory M x :=
    ipra_fact [hmod, hm_eq] => le_congr (.eqRefl (two + B)) hm_eq.eqSymm hmod
  exact hzero hkern hpair hpm hdeg hm_ge

/-- Opaque-`OrderProgram` self-`normTags` cardinality upper bound `card ≤ p.d`. -/
theorem orderProgram_normTags_self_card_le
    {M : PRAModel} {x : M.V} (p q : OrderProgram)
    {F₀ ν : PTm 2} {n' k B : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (cong : (p.enlarged.normTags q.enlarged F₀ ν n' k).ProductCongruence M x k)
    (hzero : ∀ {T W R m H' A U L' : PTm 1},
      PrimeKernel M x p.enlarged.E p.d m T →
      kernelPair p.enlarged.E p.enlarged.e p.d T W R m H' A U L' ∈ theory M x →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x →
      le (two + B) m ∈ theory M x →
      ((p.enlarged.normTags q.enlarged F₀ ν n' k).label
        ((p.enlarged.normTags q.enlarged F₀ ν n' k).shifted T m
          (p.enlarged.normTags q.enlarged F₀ ν n' k).principal) ≐ zero) ∈ theory M x) :
    le (p.enlarged.normTags q.enlarged F₀ ν n' k).card p.d ∈ theory M x :=
  (orderProgram_normTags_self_selectedProjection p q ord pres cong hzero).card_le ord ord pres cong

end SelfSelectedProjection

-- ============================================================================
-- Section 3: Unconditional `SelectedProjection` and `card ≤ 2` bounds
-- ============================================================================

section UnconditionalBounds

/-- Unconditional self-`SelectedProjection` on the Gaussian maximal overorder `ℤ[i]`
with cutoff `B := one` (`m ≥ 3`). -/
theorem binaryZero_self_selectedProjection {M : PRAModel} {x : M.V} :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let p := traceToOrderProgram B₀ one
    let k := (two * two) * classDenominator p.d p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p B₀.C) (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e p.d p.enlarged.D k modFourTag
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    p.SelectedProjection p M x F G one p.d := by
  intro B₀ p k ν F G
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    of_derivation .nil binaryZero_orderData
  have h4pos : le one (two * two) ∈ theory M x :=
    of_derivation .nil (Common.one_le_mul two two Common.one_le_two Common.one_le_two)
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord h4pos
  have h4k : dvd (two * two) k ∈ theory M x :=
    of_derivation .nil (dvd_of_multiple (k := classDenominator p.d p.enlarged.D) (.eqRefl _))
  refine orderProgram_normTags_self_selectedProjection p seedOrderProgram
    (F₀ := modFourTag) (ν := ν) (n' := two) (k := k) (B := one) hord pres
    ((binaryZero_relativeNorm M x).product_congruence
      (binaryZero_enlarged_normTag_at_dim M x) pres h4k) ?_
  intro T W R m H' A U L' hkern hpair hpm hdeg hm_ge
  have hgt2m : lt two m ∈ theory M x := by
    ipra_derive [hm_ge]; exact lt_of_lt_of_le (le_of_eq_add (d := zero) (by ipra_ring)) hm_ge
  have hp2 : prime two ∈ theory M x := of_derivation .nil AnalyticNumberTheory.PhiLower.prime_two
  have hpow := rem_eq_one_of_primePowWitness p hord hpm hkern hdeg hp2 hgt2m
    (Supported.pure fun _ => PrimePowWitness.binary zero)
  have hpw2 : (pw two (succ (succ zero)) ≐ two * two) ∈ theory M x :=
    of_derivation .nil ((pw_succ two (succ zero)).eqTrans
      (congrMul ((pw_succ two zero).eqTrans
        ((congrMul (pw_zero two) (.eqRefl two)).eqTrans (one_mul two))) (.eqRefl two)))
  have hmod4 : (rem m (two * two) ≐ one) ∈ theory M x :=
    ipra_fact [hpow, hpw2] => (congrAp2 remF (.eqRefl m) hpw2).eqSymm.eqTrans hpow
  have hpdeg : prime (kernelDegree p.enlarged.E (identityMat p.d) p.d T m) ∈ theory M x := by
    ipra_derive [hpm, hdeg]; exact AnalyticNumberTheory.Valuation.prime_congr hdeg.eqSymm hpm
  have hmod4deg : (rem (kernelDegree p.enlarged.E (identityMat p.d) p.d T m) (two * two) ≐ one)
      ∈ theory M x := by
    ipra_derive [hmod4, hdeg]; exact (congrAp2 remF hdeg (.eqRefl (two * two))).eqTrans hmod4
  exact binaryZero_prime_kernel_zero M x hpair hpdeg hmod4deg

/-- Unconditional `card ≤ 2` upper bound on the joint mod-4 and relative-norm image of `ℤ[i]`. -/
theorem binaryZero_tagImage_card_le_two {M : PRAModel} {x : M.V} :
    let B₀ := TraceOrder.binary (zero : PTm 1)
    let p := traceToOrderProgram B₀ one
    let k := (two * two) * classDenominator p.d p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p B₀.C) (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e p.d p.enlarged.D k modFourTag
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    le (p.enlarged.tagImage F G).card two ∈ theory M x := by
  intro B₀ p k ν F G
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    of_derivation .nil binaryZero_orderData
  have hle_d : le (p.enlarged.tagImage F G).card p.d ∈ theory M x :=
    binaryZero_selectedProjection_card_le hord binaryZero_self_selectedProjection
  have hd_eq : (p.d ≐ two) ∈ theory M x :=
    of_derivation .nil ((pw_succ two zero).eqTrans
      ((congrMul (pw_zero two) (.eqRefl two)).eqTrans (one_mul two)))
  exact ipra_fact [hle_d, hd_eq] => le_congr (.eqRefl _) hd_eq hle_d

/-- Unconditional self-`SelectedProjection` on any imaginary quadratic maximal overorder
`𝒪_{-d}` (`d` prime, `d + 1 = 4c`) with cutoff `B := d` (`m ≥ d + 2`). -/
theorem quadratic_self_selectedProjection {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    p.SelectedProjection p M x F G d two := by
  intro p k ν F G
  have hodd : (par d ≐ one) ∈ theory M x := by
    ipra_derive [hd, disc]; exact (disc_parities_three hd disc).andE₁
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [disc]; exact quadraticCertificate_orderData disc
  have hdpos : le one d ∈ theory M x := by
    ipra_derive [hd]; exact le_trans Common.one_le_two hd.andE₁
  have pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k :=
    OrderProgram.enlarged_multiple (p := p) hord hdpos
  have hdk : dvd d k ∈ theory M x :=
    of_derivation .nil (dvd_of_multiple (k := classDenominator two p.enlarged.D) (.eqRefl _))
  refine orderProgram_normTags_self_selectedProjection p seedOrderProgram
    (F₀ := legendreNormTag d) (ν := ν) (n' := two) (k := k) (B := d) hord pres
    ((quadratic_relativeNorm M x disc).product_congruence
      (quadratic_enlarged_normTag M x hd hodd disc) pres hdk) ?_
  intro T W R m H' A U L' hkern hpair hpm hdeg hm_ge
  have hdm : lt d m ∈ theory M x := by
    ipra_derive [hm_ge]; exact lt_of_lt_of_le (lt_two_add d) hm_ge
  have hcopm : (gcd d m ≐ one) ∈ theory M x := by
    ipra_derive [hd, hpm, hdm]; exact coprime_of_prime_lt hd hpm hdm
  have hw : Supported (theory M x) (fun Γ => NegSquareWitness Γ p.E p.e p.d d) :=
    (Supported.fact disc).map fun disc' => NegSquareWitness.quadratic disc'
  have hlegm : (rb d m ≐ one) ∈ theory M x :=
    rb_d_one_of_negSquareWitness p hord hd disc hpm hdm hkern hdeg hw
  have hpdeg : prime (kernelDegree p.enlarged.E (identityMat two) two T m) ∈ theory M x := by
    ipra_derive [hpm, hdeg]; exact AnalyticNumberTheory.Valuation.prime_congr hdeg.eqSymm hpm
  have hcopdeg : (gcd d (kernelDegree p.enlarged.E (identityMat two) two T m) ≐ one) ∈ theory M x := by
    ipra_derive [hcopm, hdeg]; exact (Gcd.congrGcd (.eqRefl d) hdeg).eqTrans hcopm
  have hlegdeg : (rb d (kernelDegree p.enlarged.E (identityMat two) two T m) ≐ one) ∈ theory M x := by
    ipra_derive [hlegm, hdeg]
    exact (congrMonus (.eqRefl one) (congrAp2 _ (.eqRefl d) (congrPairT (.eqRefl d) hdeg))).eqTrans hlegm
  exact quadratic_prime_kernel_zero M x hd hodd disc hpair hpdeg hcopdeg hlegdeg

/-- Unconditional `card ≤ 2` upper bound on the joint Legendre-symbol and relative-norm image
of any imaginary quadratic maximal overorder `𝒪_{-d}` (`d` prime, `d + 1 = 4c`). -/
theorem quadratic_tagImage_card_le_two {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d + one ≐ two * two * c) ∈ theory M x) :
    let p := traceToOrderProgram (RationalQuadratic.certificate c d) c
    let k := d * classDenominator two p.enlarged.D
    let ν := cyclicReader p seedOrderProgram (transportMatrix p p RationalQuadratic.conjugation)
      (projection two one) two
    let F := classResidueTag p.enlarged.E p.enlarged.e two p.enlarged.D k (legendreNormTag d)
    let G := normReader p.enlarged seedOrderProgram.enlarged ν two k
    le (p.enlarged.tagImage F G).card two ∈ theory M x := by
  intro p k ν F G
  have hodd : (par d ≐ one) ∈ theory M x := by
    ipra_derive [hd, disc]; exact (disc_parities_three hd disc).andE₁
  have hord : orderData p.E p.e p.d p.D ∈ theory M x := by
    ipra_derive [disc]; exact quadraticCertificate_orderData disc
  exact quadratic_selectedProjection_card_le hd hodd disc hord
    (quadratic_self_selectedProjection hd disc)

end UnconditionalBounds

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
