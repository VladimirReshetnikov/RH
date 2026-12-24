import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DegreeOneFrobeniusSplitting
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.TraceOrderProgramBridge

/-! # Unconditional Frobenius-splitting Euler bounds for factored conductors

Combines `DegreeOneFrobeniusSplitting` with `TraceOrderProgramBridge` and a
quadratic-extended cyclotomic tower over `RationalQuadratic.certificate c_d d`
(`d + 1 = 4 c_d`, `prime d`, `par d = 1`, `q < d`) along any
`DescendingPrimeFactors.Conductor D x q`:

1. `conductor_quadratic_exists_frobSplitOrder`: constructs a quadratic-extended
   cyclotomic `TraceOrder` `A_S` of degree `2 * φ(q)` and entry bound `c_d`
   whose degree-1 prime kernels on `(traceToOrderProgram A_S c_d).enlarged`
   unconditionally split both `m ≡ 1 (mod q)` and `(d/m) = 1` for every prime
   `m ≥ 2 + d`.
2. `conductor_natEuler_modOne_lower`: unconditional `natEulerTable` Euler lower
   bound for `modOnePrimeSelector` at cutoff `B := q`.
3. `conductor_quadratic_natEuler_split_lower`: unconditional `natEulerTable`
   Euler lower bound for `quadSplitPrimeSelector` at cutoff `B := d`.
4. `quadTwist_singleWindow_of_conductor`: single-window quadratic-twist
   prime-layer lower bound driven solely by `Conductor D x q` (no Frobenius
   hypotheses).
5. `quadTwist_geomShell_of_conductor_and_disc`: geometric-shell quadratic-twist
   prime-layer lower bound driven solely by `Conductor D x q` and
   `d + 1 = 4 c_d` with `q < d` (no Frobenius hypotheses).

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalDeterminantFamily (boundedEntries)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder tensor_height_one)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData Tower standard_unit tensor_unit)
open LeanProofs.IPRA.AnalyticNumberTheory.CyclotomicDegrees (binary_degree odd_degree product_degree)
open LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors (Away Chain Conductor)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow (layer layerInput width)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.WeightedSelection (denominator weight)

-- ============================================================================
-- Section 1: Quadratic-extended cyclotomic tower along a descending prime chain
-- ============================================================================

/-- Data carried along a descending prime-power chain rooted at a quadratic
order of discriminant `-d` (`d + 1 = 4 c_d`). Good reduction holds at every
prime strictly below both the current chain limit `t` and `d`. -/
private structure QuadTowerBelow (Γ : List (Fm PTm 1)) (A : TraceOrder 1)
    (M t c_d d : PTm 1) : Prop where
  valid : Γ ⊢[PRAAx] A.valid
  field : Γ ⊢[PRAAx] A.field
  unit_rect : Γ ⊢[PRAAx] integerRect A.a A.dim one
  entries : Γ ⊢[PRAAx] boundedEntries A.E A.dim A.dim c_d
  dim_two : Γ ⊢[PRAAx] le two A.dim
  dim_eq : Γ ⊢[PRAAx] A.dim ≐ two * phi M
  pos_M : Γ ⊢[PRAAx] le one M
  pos_c : Γ ⊢[PRAAx] le one c_d
  away : Away Γ M t
  unitBound : ∀ {p : PTm 1}, (Γ ⊢[PRAAx] prime p) → (Γ ⊢[PRAAx] A.unitBound p)
  good : ∀ {p : PTm 1}, (Γ ⊢[PRAAx] prime p) → (Γ ⊢[PRAAx] lt p t) →
    (Γ ⊢[PRAAx] lt p d) → (Γ ⊢[PRAAx] A.goodAt p)

private theorem QuadTowerBelow.toTower {Γ : List (Fm PTm 1)} {A : TraceOrder 1}
    {M t s c_d d : PTm 1} (h : QuadTowerBelow Γ A M t c_d d)
    (hst : Γ ⊢[PRAAx] le s t) (hsd : Γ ⊢[PRAAx] le s d) :
    Tower Γ A s :=
  ⟨h.valid, h.field, h.unitBound, fun hp hps => h.good hp (lt_of_lt_of_le hps hst) (lt_of_lt_of_le hps hsd)⟩

private theorem chain_exists_quadFrobTower {D : PRAModel} {x : D.V} {M limit c_d d : PTm 1}
    (c : Chain D x M limit)
    (hd : prime d ∈ theory D x)
    (disc : (d + one ≐ two * two * c_d) ∈ theory D x)
    (hMd : lt M d ∈ theory D x) :
    ∃ (A : TraceOrder 1),
      Supported (theory D x) (fun Γ => QuadTowerBelow Γ A M limit c_d d) ∧
      Supported (theory D x) (fun Γ => NegSquareWitness Γ A.E A.a A.dim d) ∧
      (∀ (C : TraceOrder 1) (c_C : PTm 1) {m T : PTm 1},
        LiftPrimePow D x A C →
        orderData C.E C.a C.dim c_C ∈ theory D x →
        prime m ∈ theory D x → lt M m ∈ theory D x →
        PrimeKernel D x (OrderProgram.mk C.E C.a C.dim c_C).enlarged.E C.dim m T →
        (kernelDegree (OrderProgram.mk C.E C.a C.dim c_C).enlarged.E
          (identityMat C.dim) C.dim T m ≐ m) ∈ theory D x →
        (rem m M ≐ rem one M) ∈ theory D x) := by
  induction c with
  | start t =>
    let Q := RationalQuadratic.certificate c_d d
    have hqt : Supported (theory D x) (fun Γ => QuadTowerBelow Γ Q one t c_d d) :=
      ((Supported.fact hd).and (Supported.fact disc)).map fun ⟨hd', disc'⟩ =>
        have hc : _ ⊢[PRAAx] le one c_d :=
          OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) disc' (le_add_left one d))
        have tw : Tower _ Q d := Tower.quadratic hd' (RationalQuadratic.certificate_valid disc')
        have hphi1 : _ ⊢[PRAAx] Q.dim ≐ two * phi one :=
          (Common.mul_one_right two).eqSymm.eqTrans
            (congrMul (.eqRefl two) AnalyticNumberTheory.EulerProduct.phi_one.eqSymm)
        ⟨tw.valid, tw.field, standard_unit (A := Q) tw.valid.andE₁ rfl,
          RationalQuadratic.basis_entries hc, le_refl two, hphi1, le_refl one, hc,
          Away.start t, tw.unit, fun hp _ hpd => tw.good hp hpd⟩
    have hneg : Supported (theory D x) (fun Γ => NegSquareWitness Γ Q.E Q.a Q.dim d) :=
      (Supported.fact disc).map fun disc' => NegSquareWitness.quadratic disc'
    refine ⟨Q, hqt, hneg, ?_⟩
    intro _ _ m _ _ _ _ _ _ _
    exact of_derivation .nil ((AnalyticNumberTheory.Euler.rem_one m).eqTrans
      (AnalyticNumberTheory.Euler.rem_one one).eqSymm)
  | @adjoin N t p base e hp small odd ih =>
    have hN_pos : le one N ∈ theory D x := base.positive
    have hpe1_pos : le one (pw p (succ e)) ∈ theory D x := by
      ipra_derive [hp]
      exact pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ e)
    have hNd : lt N d ∈ theory D x := by
      ipra_derive [hpe1_pos, hMd]
      exact lt_of_le_of_lt (le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N hpe1_pos)) hMd
    have hpd : lt p d ∈ theory D x := by
      ipra_derive [hp, hN_pos, hMd]
      have h1 : [prime p, le one N, lt (pw p (succ e) * N) d] ⊢[PRAAx] le p (pw p (succ e)) :=
        le_congr (one_mul p) (pw_succ p e).eqSymm
          (mul_le_mul_right p (pw_one_le (le_trans Common.one_le_two hp.andE₁) e))
      have h2 : [prime p, le one N, lt (pw p (succ e) * N) d] ⊢[PRAAx]
          le (pw p (succ e)) (pw p (succ e) * N) :=
        le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hN_pos)
      exact lt_of_le_of_lt (le_trans h1 h2) hMd
    obtain ⟨A, hqtA, hnegA, frob⟩ := ih hNd
    let B := TraceOrder.cyclotomic p (pred p) (pw p e)
    have hqt' : Supported (theory D x) (fun Γ => QuadTowerBelow Γ (B.tensor A) (pw p (succ e) * N) p c_d d) :=
      (hqtA.and ((Supported.fact hp).and ((Supported.fact small).and ((Supported.fact odd).and (Supported.fact hpd))))).map
        fun ⟨qA, hp', small', odd', hpd'⟩ =>
          have hst : _ ⊢[PRAAx] le (succ p) t := small'
          have hsd : _ ⊢[PRAAx] le (succ p) d := hpd'
          have twA : Tower _ A (succ p) := qA.toTower hst hsd
          have twBA : Tower _ (B.tensor A) p := twA.adjoin_odd e hp' (le_refl (succ p)) odd'
          have size := prime_eq_succ_pred hp'
          have pos_pe := pw_one_le (le_trans Common.one_le_two hp'.andE₁) e
          have vB := TraceOrder.cyclotomic_valid pos_pe hp'.andE₁ (size.eqTrans (succ_eq_add_one _))
          have uB := standard_unit (A := B) vB.andE₁ rfl
          have eB := RationalCyclotomic.basis_entries (pred p) pos_pe
          have eq_pe : _ ⊢[PRAAx] pw p (succ e) ≐ pw p e * succ (pred p) :=
            (pw_succ p e).eqTrans (congrMul (.eqRefl _) size)
          have pos_pe1 : _ ⊢[PRAAx] le one (pw p (succ e)) :=
            pw_one_le (le_trans Common.one_le_two hp'.andE₁) (succ e)
          have hdimB : _ ⊢[PRAAx] B.dim ≐ phi (pw p (succ e)) :=
            (odd_degree (e := e) hp' size (.eqRefl (pw p e))).eqTrans
              (congrAp2 (sumF totBody) eq_pe.eqSymm eq_pe.eqSymm)
          have cop_peN : _ ⊢[PRAAx] gcd (pw p (succ e)) N ≐ one :=
            qA.away.coprime (succ e) hp' small'
          have hdimBA : _ ⊢[PRAAx] (B.tensor A).dim ≐ two * phi (pw p (succ e) * N) :=
            ((congrMul hdimB qA.dim_eq).eqTrans
              ((mul_comm _ _).eqTrans ((mul_assoc _ _ _).eqTrans
                (congrMul (.eqRefl two) (mul_comm (phi N) (phi (pw p (succ e)))))))).eqTrans
              (congrMul (.eqRefl two) (product_degree pos_pe1 qA.pos_M cop_peN (.eqRefl _) (.eqRefl _)))
          have hdim2 : _ ⊢[PRAAx] le two (B.tensor A).dim :=
            le_trans qA.dim_two (le_congr (one_mul A.dim) (.eqRefl _) (mul_le_mul_right A.dim vB.andE₁))
          have hunitBA : _ ⊢[PRAAx] integerRect (B.tensor A).a (B.tensor A).dim one :=
            tensor_unit vB qA.valid uB qA.unit_rect
          have hentBA : _ ⊢[PRAAx] boundedEntries (B.tensor A).E (B.tensor A).dim (B.tensor A).dim c_d :=
            tensor_height_one eB qA.entries
          ⟨twBA.valid, twBA.field, hunitBA, hentBA, hdim2, hdimBA,
            Common.one_le_mul _ _ pos_pe1 qA.pos_M, qA.pos_c,
            qA.away.extend (succ e) hp' small', twBA.unit,
            fun hq hqp hqd => twBA.good hq hqp⟩
    have hvalidA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] A.valid) := hqtA.map fun q => q.valid
    have hunitA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] integerRect A.a A.dim one) :=
      hqtA.map fun q => q.unit_rect
    have hvalidB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] B.valid) :=
      (Supported.fact hp).map fun pr =>
        have size := prime_eq_succ_pred pr
        have pos := pw_one_le (le_trans Common.one_le_two pr.andE₁) e
        TraceOrder.cyclotomic_valid pos pr.andE₁ (size.eqTrans (succ_eq_add_one _))
    have hunitB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] integerRect B.a B.dim one) :=
      hvalidB.map fun vb => standard_unit (A := B) vb.andE₁ rfl
    have hwB : Supported (theory D x) (fun Γ => PrimePowWitness Γ B.E B.dim p e) :=
      ((Supported.fact hp).and (Supported.fact odd)).map fun ⟨pr, gt⟩ =>
        PrimePowWitness.cyclotomic e pr gt
    have hnegBA : Supported (theory D x) (fun Γ => NegSquareWitness Γ (B.tensor A).E (B.tensor A).a (B.tensor A).dim d) :=
      (hnegA.and (hvalidB.and (hvalidA.and hunitB))).map fun ⟨w, vb, va, ub⟩ =>
        w.tensorRight vb va ub
    refine ⟨B.tensor A, hqt', hnegBA, ?_⟩
    intro C c_C m T hlift ordC hm hlt pk hdeg
    have hpm : lt p m ∈ theory D x := by
      ipra_derive [hp, hN_pos, hlt]
      have h1 : [prime p, le one N, lt (pw p (succ e) * N) m] ⊢[PRAAx] le p (pw p (succ e)) :=
        le_congr (one_mul p) (pw_succ p e).eqSymm
          (mul_le_mul_right p (pw_one_le (le_trans Common.one_le_two hp.andE₁) e))
      have h2 : [prime p, le one N, lt (pw p (succ e) * N) m] ⊢[PRAAx]
          le (pw p (succ e)) (pw p (succ e) * N) :=
        le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hN_pos)
      exact lt_of_le_of_lt (le_trans h1 h2) hlt
    have hNm : lt N m ∈ theory D x := by
      ipra_derive [hpe1_pos, hlt]
      exact lt_of_le_of_lt (le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N hpe1_pos)) hlt
    have hpe1_2 : le two (pw p (succ e)) ∈ theory D x := by
      ipra_derive [hp]
      exact le_trans hp.andE₁ (le_congr (one_mul p) (pw_succ p e).eqSymm
        (mul_le_mul_right p (pw_one_le (le_trans Common.one_le_two hp.andE₁) e)))
    have hrm_p := rem_eq_one_of_primePowWitness (OrderProgram.mk C.E C.a C.dim c_C) ordC hm pk hdeg hp hpm
      (hlift p e (LiftPrimePow.tensorLeft B A hvalidB hvalidA hunitA p e hwB))
    have hrm_p' : (rem m (pw p (succ e)) ≐ rem one (pw p (succ e))) ∈ theory D x := by
      ipra_derive [hpe1_2, hrm_p]
      exact hrm_p.eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two hpe1_2)) hpe1_2).andE₂.eqSymm
    have hrm_N := frob C c_C (LiftPrimePow.trans (LiftPrimePow.tensorRight B A hvalidB hvalidA hunitB) hlift)
      ordC hm hNm pk hdeg
    have hcop : (gcd (pw p (succ e)) N ≐ one) ∈ theory D x := by
      obtain ⟨Δ, u, qA, pr, sm⟩ := (hqtA.and ((Supported.fact hp).and (Supported.fact small))).obtain_context
      exact of_derivation u (qA.away.coprime (succ e) pr sm)
    ipra_derive [hcop, hrm_p', hrm_N]
    exact rem_mul_coprime_congr_one hcop hrm_p' hrm_N

-- ============================================================================
-- Section 2: Unconditional Frobenius-splitting orders and Euler bounds
-- ============================================================================

/-- Every factored `Conductor D x q` together with a prime quadratic discriminant
`d + 1 = 4 c_d`, `par d = 1`, `q < d` produces a quadratic-extended cyclotomic
`TraceOrder` `A_S` of degree `2 * phi q` and entry bound `c_d` whose degree-1
prime kernels unconditionally split both `m ≡ 1 (mod q)` and `(d/m) = 1` for
every prime `m ≥ 2 + d`. -/
theorem conductor_quadratic_exists_frobSplitOrder {D : PRAModel} {x : D.V} {q c_d d : PTm 1}
    (c : Conductor D x q)
    (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x)
    (disc : (d + one ≐ two * two * c_d) ∈ theory D x)
    (hqd : lt q d ∈ theory D x) :
    ∃ (A_S : TraceOrder 1),
      Supported (theory D x) (fun Γ => IndexData Γ A_S c_d) ∧
      (A_S.dim ≐ two * phi q) ∈ theory D x ∧
      le A_S.dim (two * phi q) ∈ theory D x ∧
      (∀ m T, prime m ∈ theory D x → le (two + d) m ∈ theory D x →
        PrimeKernel D x (traceToOrderProgram A_S c_d).enlarged.E A_S.dim m T →
        (kernelDegree (traceToOrderProgram A_S c_d).enlarged.E
          (identityMat A_S.dim) A_S.dim T m ≐ m) ∈ theory D x →
        (rem m q ≐ rem one q) ∈ theory D x ∧ (rb d m ≐ one) ∈ theory D x) := by
  have h2q : le two q ∈ theory D x := c.two_le
  have h2d : lt two d ∈ theory D x := by
    ipra_derive [h2q, hqd]; exact lt_of_le_of_lt h2q hqd
  obtain ⟨a, N, t, chain, lo, eq⟩ := c
  have hNd : lt N d ∈ theory D x := by
    ipra_derive [eq, hqd]
    have h2pos : [pw two (succ (succ a)) * N ≐ q, lt q d] ⊢[PRAAx] le one (pw two (succ (succ a))) :=
      pw_one_le Common.one_le_two (succ (succ a))
    exact lt_of_le_of_lt (le_congr (one_mul N) eq (mul_le_mul_right N h2pos)) hqd
  obtain ⟨A, hqtA, hnegA, frob⟩ := chain_exists_quadFrobTower chain hd disc hNd
  let B := TraceOrder.binary a
  let AS := B.tensor A
  have hidx : Supported (theory D x) (fun Γ => IndexData Γ AS c_d) :=
    (hqtA.and ((Supported.fact lo).and ((Supported.fact h2d).and (Supported.fact eq)))).map
      fun ⟨qA, lo', h2d', _⟩ =>
        have twA : Tower _ A (succ two) := qA.toTower lo' h2d'
        have hf : _ ⊢[PRAAx] AS.field := twA.binary_field a PhiLower.prime_two (le_refl (succ two))
        have vB : _ ⊢[PRAAx] B.valid := (TraceOrder.binary_marked a).andE₁
        have hv : _ ⊢[PRAAx] AS.valid := TraceOrder.tensor_valid vB qA.valid
        have uB : _ ⊢[PRAAx] integerRect B.a B.dim one := standard_unit (A := B) vB.andE₁ rfl
        have hu : _ ⊢[PRAAx] integerRect AS.a AS.dim one := tensor_unit vB qA.valid uB qA.unit_rect
        have he : _ ⊢[PRAAx] boundedEntries AS.E AS.dim AS.dim c_d :=
          tensor_height_one (RationalNegacyclic.basis_entries (pw two (succ a))) qA.entries
        have hd2 : _ ⊢[PRAAx] le two AS.dim :=
          le_trans qA.dim_two (le_congr (one_mul A.dim) (.eqRefl _) (mul_le_mul_right A.dim vB.andE₁))
        ⟨hv, hf, hu, he, hd2, qA.pos_c⟩
  have hdeg : (AS.dim ≐ two * phi q) ∈ theory D x := by
    obtain ⟨Δ, u, qA, lo', eq'⟩ := (hqtA.and ((Supported.fact lo).and (Supported.fact eq))).obtain_context
    have eq_2a : Δ ⊢[PRAAx] pw two (succ (succ a)) ≐ pw two (succ a) * two := pw_succ two (succ a)
    have hdimB : Δ ⊢[PRAAx] B.dim ≐ phi (pw two (succ (succ a))) :=
      (binary_degree a PhiLower.prime_two).eqTrans (congrAp2 (sumF totBody) eq_2a.eqSymm eq_2a.eqSymm)
    have hpos_2a : Δ ⊢[PRAAx] le one (pw two (succ (succ a))) := pw_one_le Common.one_le_two (succ (succ a))
    have hcop : Δ ⊢[PRAAx] gcd (pw two (succ (succ a))) N ≐ one :=
      qA.away.coprime (succ (succ a)) PhiLower.prime_two lo'
    have hstep : Δ ⊢[PRAAx] AS.dim ≐ two * phi (pw two (succ (succ a)) * N) :=
      ((congrMul hdimB qA.dim_eq).eqTrans
        ((mul_comm _ _).eqTrans ((mul_assoc _ _ _).eqTrans
          (congrMul (.eqRefl two) (mul_comm (phi N) (phi (pw two (succ (succ a)))))))))
        |>.eqTrans (congrMul (.eqRefl two) (product_degree hpos_2a qA.pos_M hcop (.eqRefl _) (.eqRefl _)))
    exact of_derivation u (hstep.eqTrans (congrMul (.eqRefl two) (congrAp2 (sumF totBody) eq' eq')))
  have hle : le AS.dim (two * phi q) ∈ theory D x := by
    ipra_derive [hdeg]; exact le_congr (.eqRefl _) hdeg (le_refl _)
  have hvalidA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] A.valid) := hqtA.map fun q => q.valid
  have hunitA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] integerRect A.a A.dim one) :=
    hqtA.map fun q => q.unit_rect
  have hvalidB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] B.valid) :=
    Supported.pure fun _ => (TraceOrder.binary_marked a).andE₁
  have hunitB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] integerRect B.a B.dim one) :=
    hvalidB.map fun vb => standard_unit (A := B) vb.andE₁ rfl
  have hw2 : Supported (theory D x) (fun Γ => PrimePowWitness Γ AS.E AS.dim two (succ a)) :=
    LiftPrimePow.tensorLeft B A hvalidB hvalidA hunitA two (succ a)
      (Supported.pure fun _ => PrimePowWitness.binary a)
  have hwI : Supported (theory D x) (fun Γ => NegSquareWitness Γ AS.E AS.a AS.dim one) :=
    (hvalidB.and (hvalidA.and hunitA)).map fun ⟨vb, va, ua⟩ =>
      (NegSquareWitness.binary a).tensorLeft vb va ua
  have hwJ : Supported (theory D x) (fun Γ => NegSquareWitness Γ AS.E AS.a AS.dim d) :=
    (hnegA.and (hvalidB.and (hvalidA.and hunitB))).map fun ⟨w, vb, va, ub⟩ =>
      w.tensorRight vb va ub
  refine ⟨AS, hidx, hdeg, hle, ?_⟩
  intro m T hm hge pk hker
  have ⟨hrm4, hrb⟩ := frob_quadratic_of_binary_and_disc AS c_d hidx hw2 hwI hwJ hd hodd hm hge pk hker
  have hqm : lt q m ∈ theory D x := by
    ipra_derive [hqd, hge]
    exact lt_of_lt_of_le hqd (le_trans (le_add_left d two) hge)
  have h2m : lt two m ∈ theory D x := by
    ipra_derive [h2q, hqm]; exact lt_of_le_of_lt h2q hqm
  have ordS := traceToOrderProgram_mem_orderData hidx
  have hrm_2a : (rem m (pw two (succ (succ a))) ≐ one) ∈ theory D x :=
    rem_eq_one_of_primePowWitness (traceToOrderProgram AS c_d) ordS hm pk hker
      (of_derivation .nil PhiLower.prime_two) h2m hw2
  have hNm : lt N m ∈ theory D x := by
    ipra_derive [eq, hqm]
    have h2pos : [pw two (succ (succ a)) * N ≐ q, lt q m] ⊢[PRAAx] le one (pw two (succ (succ a))) :=
      pw_one_le Common.one_le_two (succ (succ a))
    exact lt_of_le_of_lt (le_congr (one_mul N) eq (mul_le_mul_right N h2pos)) hqm
  have hrm_N := frob AS c_d (LiftPrimePow.tensorRight B A hvalidB hvalidA hunitB) ordS hm hNm pk hker
  have hcop : (gcd (pw two (succ (succ a))) N ≐ one) ∈ theory D x := by
    obtain ⟨Δ, u, qA, lo'⟩ := (hqtA.and (Supported.fact lo)).obtain_context
    exact of_derivation u (qA.away.coprime (succ (succ a)) PhiLower.prime_two lo')
  have hrm_2a' : (rem m (pw two (succ (succ a))) ≐ rem one (pw two (succ (succ a)))) ∈ theory D x := by
    ipra_derive [hrm_2a]
    have h4 : [rem m (pw two (succ (succ a))) ≐ one] ⊢[PRAAx] le two (pw two (succ (succ a))) :=
      le_trans (le_refl two) (le_congr (one_mul two) (pw_succ two (succ a)).eqSymm
        (mul_le_mul_right two (pw_one_le Common.one_le_two (succ a))))
    exact hrm_2a.eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two h4)) h4).andE₂.eqSymm
  have hrm_q : (rem m q ≐ rem one q) ∈ theory D x := by
    ipra_derive [eq, hcop, hrm_2a', hrm_N]
    exact (congrAp2 remF (.eqRefl m) eq.eqSymm).eqTrans
      ((rem_mul_coprime_congr_one hcop hrm_2a' hrm_N).eqTrans (congrAp2 remF (.eqRefl one) eq))
  exact ⟨hrm_q, hrb⟩

/-- Unconditional `natEulerTable` Euler lower bound for primes `m ≡ 1 (mod q)`
driven solely by `Conductor D x q` (at cutoff `B := q`). -/
theorem conductor_natEuler_modOne_lower {D : PRAModel} {x : D.V} {q L N mult : PTm 1}
    (c : Conductor D x q)
    (hL : le two L ∈ theory D x)
    (hN : (two + N ≐ pw two L) ∈ theory D x)
    (hmult : le (phi q) mult ∈ theory D x) :
    ∃ (A_H : TraceOrder 1),
      Supported (theory D x) (fun Γ => IndexData Γ A_H one) ∧
      (A_H.dim ≐ phi q) ∈ theory D x ∧
      let p_H := traceToOrderProgram A_H one
      le (L * pw (denominator natEulerTable N q) mult)
         (lowerCoefficient p_H.enlarged.e A_H.dim p_H.enlarged.D q *
            pw (weight natEulerTable modOnePrimeSelector N q) mult) ∈ theory D x := by
  obtain ⟨A_H, hidx, hdeg, hle, _, frob⟩ := conductor_exists_frobSplitOrder c
  have hmult' : le A_H.dim mult ∈ theory D x := by
    ipra_derive [hle, hmult]; exact le_trans hle hmult
  refine ⟨A_H, hidx, hdeg, ?_⟩
  exact traceIndexData_kernel_natEuler_lower A_H one modOnePrimeSelector hidx hL hN hmult'
    fun j m T hmod hp hge pk hker => by
      have hqm : lt q m ∈ theory D x := by
        ipra_derive [hmod, hge]
        exact le_trans (le_congr (by ipra_ring : _ ⊢[PRAAx] one + q ≐ succ q) (.eqRefl _)
          (add_le_add_right q Common.one_le_two)) (le_congr (.eqRefl _) hmod.eqSymm hge)
      have hm_prime : prime m ∈ theory D x := by
        ipra_derive [hmod, hp]; ipra_rw [hmod]; exact hp
      have hrem_m := (frob m T hm_prime hqm pk hker).1
      have hrem_j : (rem (succ (succ j)) q ≐ rem one q) ∈ theory D x := by
        ipra_derive [hmod, hrem_m]
        exact (congrAp2 remF hmod.eqSymm (.eqRefl q)).eqTrans hrem_m
      exact selected_modOnePrimeSelector_of_rem hp hrem_j

/-- Unconditional `natEulerTable` Euler lower bound for split primes
(`m ≡ 1 (mod q)` and `(d/m) = 1`) driven solely by `Conductor D x q` and
`d + 1 = 4 c_d`, `prime d`, `par d = 1`, `q < d` (at cutoff `B := d`). -/
theorem conductor_quadratic_natEuler_split_lower {D : PRAModel} {x : D.V} {q c_d d L N mult : PTm 1}
    (c : Conductor D x q)
    (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x)
    (disc : (d + one ≐ two * two * c_d) ∈ theory D x)
    (hqd : lt q d ∈ theory D x)
    (hL : le two L ∈ theory D x)
    (hN : (two + N ≐ pw two L) ∈ theory D x)
    (hmult : le (two * phi q) mult ∈ theory D x) :
    ∃ (A_S : TraceOrder 1),
      Supported (theory D x) (fun Γ => IndexData Γ A_S c_d) ∧
      (A_S.dim ≐ two * phi q) ∈ theory D x ∧
      let p_S := traceToOrderProgram A_S c_d
      le (L * pw (denominator natEulerTable N (pairT d q)) mult)
         (lowerCoefficient p_S.enlarged.e A_S.dim p_S.enlarged.D d *
            pw (weight natEulerTable quadSplitPrimeSelector N (pairT d q)) mult) ∈ theory D x := by
  obtain ⟨A_S, hidx, hdeg, hle, frob⟩ := conductor_quadratic_exists_frobSplitOrder c hd hodd disc hqd
  have hmult' : le A_S.dim mult ∈ theory D x := by
    ipra_derive [hle, hmult]; exact le_trans hle hmult
  have hdB : le d (succ d) ∈ theory D x := by ipra_derive []; exact le_succ_self d
  refine ⟨A_S, hidx, hdeg, ?_⟩
  exact traceIndexData_kernel_natEuler_lower A_S c_d quadSplitPrimeSelector hidx hL hN hmult'
    fun j m T hmod hp hge pk hker => by
      have hm_prime : prime m ∈ theory D x := by
        ipra_derive [hmod, hp]; ipra_rw [hmod]; exact hp
      have hm_ge : le (two + d) m ∈ theory D x := by
        ipra_derive [hmod, hge]
        exact le_congr (.eqRefl _) hmod.eqSymm hge
      have ⟨hrem_m, hrb_m⟩ := frob m T hm_prime hm_ge pk hker
      have hrem_j : (rem (succ (succ j)) q ≐ rem one q) ∈ theory D x := by
        ipra_derive [hmod, hrem_m]
        exact (congrAp2 remF hmod.eqSymm (.eqRefl q)).eqTrans hrem_m
      have hrb_j : (rb d (succ (succ j)) ≐ one) ∈ theory D x := by
        ipra_derive [hmod, hrb_m]; ipra_rw [← hmod]; exact hrb_m
      exact selected_quadSplitPrimeSelector_of_frob hp hd hdB hge hrem_j hrb_j

/-- Single-window quadratic-twist prime-layer lower bound driven solely by
`Conductor D x q` (all Frobenius hypotheses discharged unconditionally). -/
theorem quadTwist_singleWindow_of_conductor {D : PRAModel} {x : D.V}
    {X Y E₀ E₁ M q d : PTm 1}
    (c : Conductor D x q)
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hE₀₁ : le E₀ E₁ ∈ theory D x)
    (h1M : le (pw two E₁) (succ M) ∈ theory D x) (hMY : le M Y ∈ theory D x) :
    ∃ (A_H : TraceOrder 1),
      Supported (theory D x) (fun Γ => IndexData Γ A_H one) ∧
      (A_H.dim ≐ phi q) ∈ theory D x ∧
      (let p_H := traceToOrderProgram A_H one
       let A₁ := lowerCoefficient p_H.enlarged.e A_H.dim p_H.enlarged.D q
       le (two * ((A₁ * pw two (phi q)) * (A₁ * pw two (phi q)) *
           modOneMertensConst q * modOneMertensConst q * E₀ * quadTwistMertensConst q d * E₀))
         E₁ ∈ theory D x →
       le (pw two (monus (pw two (pred E₀)) one * E₀ * width X Y M))
          (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x) := by
  have hq : le one q ∈ theory D x := by
    have h2q := c.two_le; ipra_derive [h2q]; exact le_trans Common.one_le_two h2q
  obtain ⟨A_H, hidx, hdeg, hle, _, frob⟩ := conductor_exists_frobSplitOrder c
  refine ⟨A_H, hidx, hdeg, fun hdoub => ?_⟩
  exact quadTwist_singleWindow_of_conductorFrob A_H hx hxy hq hd hodd hcop hE₀ hE₀₁ h1M hMY hdoub
    hidx hle fun m T hm hge pk hker =>
      (frob m T hm (by
        ipra_derive [hge]
        exact le_trans (le_congr (by ipra_ring : _ ⊢[PRAAx] one + q ≐ succ q) (.eqRefl _)
          (add_le_add_right q Common.one_le_two)) hge) pk hker).1

/-- Geometric-shell quadratic-twist prime-layer lower bound driven solely by
`Conductor D x q` and `d + 1 = 4 c_d`, `prime d`, `par d = 1`, `q < d`
(all Frobenius hypotheses discharged unconditionally). -/
theorem quadTwist_geomShell_of_conductor_and_disc {D : PRAModel} {x : D.V}
    {X Y E₀ S q c_d d : PTm 1}
    (c : Conductor D x q)
    (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x)
    (disc : (d + one ≐ two * two * c_d) ∈ theory D x)
    (hqd : lt q d ∈ theory D x)
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) :
    ∃ (A_H A_S : TraceOrder 1),
      Supported (theory D x) (fun Γ => IndexData Γ A_H one) ∧
      Supported (theory D x) (fun Γ => IndexData Γ A_S c_d) ∧
      (A_H.dim ≐ phi q) ∈ theory D x ∧
      (A_S.dim ≐ two * phi q) ∈ theory D x ∧
      (let p_H := traceToOrderProgram A_H one
       let p_S := traceToOrderProgram A_S c_d
       let A₀ := lowerCoefficient p_S.enlarged.e A_S.dim p_S.enlarged.D d
       let A₁ := lowerCoefficient p_H.enlarged.e A_H.dim p_H.enlarged.D q * pw two (phi q)
       let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
       le (pw two (E₀ * pw R S)) (succ Y) ∈ theory D x →
       le (pw two (geomShellGainSum X Y E₀ R S))
          (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x) := by
  have hq : le one q ∈ theory D x := by
    have h2q := c.two_le; ipra_derive [h2q]; exact le_trans Common.one_le_two h2q
  have hdB : le d (succ d) ∈ theory D x := by ipra_derive []; exact le_succ_self d
  obtain ⟨A_H, hidx_H, hdeg_H, hle_H, _, frob_H⟩ := conductor_exists_frobSplitOrder c
  obtain ⟨A_S, hidx_S, hdeg_S, hle_S, frob_S⟩ :=
    conductor_quadratic_exists_frobSplitOrder c hd hodd disc hqd
  refine ⟨A_H, A_S, hidx_H, hidx_S, hdeg_H, hdeg_S, fun hSY => ?_⟩
  exact quadTwist_geomShell_of_traceFrob A_H A_S one c_d
    hx hxy hq hd hodd hcop hdB hE₀ hidx_H hidx_S hle_H hle_S hSY
    (fun m T hm hge pk hker =>
      (frob_H m T hm (by
        ipra_derive [hge]
        exact le_trans (le_congr (by ipra_ring : _ ⊢[PRAAx] one + q ≐ succ q) (.eqRefl _)
          (add_le_add_right q Common.one_le_two)) hge) pk hker).1)
    (fun m T hm hge pk hker => frob_S m T hm hge pk hker)

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
