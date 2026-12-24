import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedCounts
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedDegrees
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedSieve
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.QuadraticTwistSplitLowerBridge
import IPRADerivations.Foundations.ShiftedHistogram

/-! # Automatic `natEulerTable` projection for `OrderProgram.euler_lower`

Eliminates all auxiliary projection witnesses (`V`, `g_map`, `keep`, `fit`, `cap`,
and the `succ` slack on `lowerCoefficient`) when transporting
`MaximalOrderEulerLower.OrderProgram.euler_lower` onto `natEulerTable`:

1. **Prime-power-of-two bounds & coefficient positivity**:
   `prime_lt_pow_two_of_two_le`, `slot_lt_of_prime_le_pow_two`,
   `lowerCoefficient_ge_one`.
2. **Automatic `OrderProgram` → `natEulerTable` lower bounds**:
   `orderProgram_auto_natEuler_lower` and its cutoff-independent kernel
   specialization `orderProgram_kernel_natEuler_lower`, deriving `keep`, `fit`,
   `rows`, and `cap` directly from `OrderProgram.enlarged_maximal`,
   `ClassTable.{ordered_valid, ordered_small, ordered_degree, ordered_degree_copies,
   ordered_cut}`, and `NaturalHistogram.count_prefix`.
3. **Selector & quadratic-twist window/shell bridges without `succ` slack**:
   `selected_modOnePrimeSelector_of_rem`, `selected_quadSplitPrimeSelector_of_frob`
   (discharging `gcd (succ (succ j)) d ≐ one` automatically from `d ≤ succ B`),
   `quadTwist_singleWindow_of_cyclotomic{Order,Kernel}`,
   `quadTwist_geomShell_of_numberFieldOrders`, and
   `quadTwist_geomShell_of_frobSplitting`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.NaturalHistogram (count count_prefix)
open LeanProofs.IPRA.Foundations.WeightedSelection (denominator weight selected)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP_of_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow (width layer layerInput)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Prime vs. `2^L`, slot bounds, and `lowerCoefficient ≥ 1`
-- ============================================================================

private theorem le_of_succ_le_succ_op {a b : PTm n} (h : Γ ⊢[PRAAx] le (succ a) (succ b)) :
    Γ ⊢[PRAAx] le a b :=
  (succ_monus_succ a b).eqSymm.eqTrans h

/-- Any prime `p ≤ 2^L` with `L ≥ 2` is strictly less than `2^L`, since `2^L ≥ 4` is even. -/
theorem prime_lt_pow_two_of_two_le {p L : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hL : Γ ⊢[PRAAx] le two L)
    (hle : Γ ⊢[PRAAx] le p (pw two L)) :
    Γ ⊢[PRAAx] lt p (pw two L) := by
  refine .orE (eq_or_ne p (pw two L)) ?_ ?_
  · let Δ := (p ≐ pw two L) :: Γ
    have hLpos : Δ ⊢[PRAAx] L ≐ succ (pred L) :=
      Common.pos_of_one_le (le_trans (le_succ_self one) hL.wk)
    have hpw_even : Δ ⊢[PRAAx] p ≐ two * pw two (pred L) :=
      Prf.hyp0.eqTrans
        ((Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hLpos).eqTrans
          ((pw_succ two (pred L)).eqTrans (mul_comm _ two)))
    have hrem0 : Δ ⊢[PRAAx] rem p two ≐ zero :=
      (div_mod_unique_at PhiDouble.two_pos' (q := pw two (pred L)) (r := zero)
        (hpw_even.eqTrans (add_zero _).eqSymm) (le_succ_self one)).andE₂
    have htwo_eq : Δ ⊢[PRAAx] two ≐ pw two L :=
      (prime_eq_of_dvd hp.wk (le_refl two) hrem0).eqTrans Prf.hyp0
    have hfour_le : Δ ⊢[PRAAx] le (num 4) (pw two L) := by
      have hsplit : Δ ⊢[PRAAx] L ≐ two + monus L two := eq_add_of_le hL.wk
      have hpw_split : Δ ⊢[PRAAx] pw two L ≐ pw two two * pw two (monus L two) :=
        (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hsplit).eqTrans
          (pw_add two two (monus L two))
      have hpw22 : Δ ⊢[PRAAx] pw two two ≐ num 4 :=
        (pw_succ two one).eqTrans
          ((congrMul (pw_one two) (.eqRefl two)).eqTrans (by ipra_ring))
      exact le_congr
        (Common.mul_one_right (num 4))
        hpw_split.eqSymm
        (Common.mul_le_mul (le_congr (.eqRefl _) hpw22.eqSymm (le_refl (num 4)))
          (pw_one_le (le_succ_self one) (monus L two)))
    have h42 : Δ ⊢[PRAAx] le (num 4) two := le_congr (.eqRefl _) htwo_eq.eqSymm hfour_le
    have h20 : Δ ⊢[PRAAx] le two zero := le_of_succ_le_succ_op (le_of_succ_le_succ_op h42)
    have hbad : Δ ⊢[PRAAx] two ≐ zero := (monus_zero two).eqSymm.eqTrans h20
    exact .botE _ (succ_ne_zero hbad)
  · exact Order.lt_of_le_of_ne hle.wk Prf.hyp0

/-- A prime `j + 2 ≤ 2^L` with `L ≥ 2` and `2 + N = 2^L` occupies a slot `j < N`. -/
theorem slot_lt_of_prime_le_pow_two {j L N : PTm n}
    (hp : Γ ⊢[PRAAx] prime (succ (succ j))) (hL : Γ ⊢[PRAAx] le two L)
    (hle : Γ ⊢[PRAAx] le (succ (succ j)) (pw two L))
    (hN : Γ ⊢[PRAAx] two + N ≐ pw two L) :
    Γ ⊢[PRAAx] lt j N := by
  have hlt := prime_lt_pow_two_of_two_le hp hL hle
  have hss : Γ ⊢[PRAAx] le (succ (succ (succ j))) (succ (succ N)) :=
    le_congr (.eqRefl _) (hN.eqSymm.eqTrans (by ipra_ring : Γ ⊢[PRAAx] two + N ≐ succ (succ N))) hlt
  exact le_of_succ_le_succ_op (le_of_succ_le_succ_op hss)

/-- `lowerCoefficient e d D B ≥ 1` unconditionally. -/
theorem lowerCoefficient_ge_one {Γ₁ : List (Fm PTm 1)} (e d D B : PTm 1) :
    Γ₁ ⊢[PRAAx] le one (lowerCoefficient e d D B) := by
  unfold lowerCoefficient
  exact le_trans (densityFactor_pos e d D) (le_add_right _ _)

-- ============================================================================
-- Section 2: Automatic `OrderProgram` → `natEulerTable` lower bounds
-- ============================================================================

private theorem subst_degreeTail_keep {b : ClassTable} (B : PTm 1) (t : PTm 1) :
    inst2 (monus (two + Syn.shift B) (succ (succ (b.orderedRows b.v).degreeTail))) t (var 0) =
      monus (two + B) (succ (succ (inst2 (b.orderedRows b.v).degreeTail t (var 0)))) := by
  unfold inst2
  rw [PTm.subst_monus, PTm.subst_add, PTm.subst_succ, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have hB : Syn.subst ![t, (var 0 : PTm 1)] (Syn.shift B) = B := by
    unfold Syn.shift
    rw [Syn.subst_subst]
    have hσ : (fun i : Fin 1 => Syn.subst ![t, (var 0 : PTm 1)] (var i.succ)) = var := by
      funext i; fin_cases i; rfl
    rw [hσ, Syn.subst_id]
  rw [hB]
  rfl

/-- Automatic transport of `OrderProgram.euler_lower` onto `natEulerTable` with zero
auxiliary projection witnesses (`V`, `g_map`, `keep`, `fit`, `cap`, or `succ` slack). -/
theorem orderProgram_auto_natEuler_lower {D : PRAModel} {x : D.V}
    (p : OrderProgram) (Sel : PTm 2) {L B N y mult : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory D x)
    (hL : le two L ∈ theory D x)
    (hN : (two + N ≐ pw two L) ∈ theory D x)
    (hmult : le p.d mult ∈ theory D x)
    (hsel :
      let qE := p.enlarged
      let b := lowerTable qE.E qE.e qE.d qE.D (pw two L)
      let g_ord := (b.orderedRows b.v).degreeTail
      let I := b.orderedCount b.v one
      ∀ i, lt i I ∈ theory D x →
        prime (succ (succ (inst2 g_ord i (var 0)))) ∈ theory D x →
        le (two + B) (succ (succ (inst2 g_ord i (var 0)))) ∈ theory D x →
        ((b.orderedRows b.v).modulus i ≐ succ (succ (inst2 g_ord i (var 0)))) ∈ theory D x →
        ((b.orderedRows b.v).degree i ≐ (b.orderedRows b.v).modulus i) ∈ theory D x →
        PrimeKernel D x qE.E p.d ((b.orderedRows b.v).modulus i) ((b.orderedRows b.v).left i) →
        selected D x Sel (inst2 g_ord i (var 0)) y) :
    le (L * pw (denominator natEulerTable N y) mult)
       (lowerCoefficient p.enlarged.e p.d p.enlarged.D B *
          pw (weight natEulerTable Sel N y) mult) ∈ theory D x := by
  let qE := p.enlarged
  let b := lowerTable qE.E qE.e qE.d qE.D (pw two L)
  let g_ord := (b.orderedRows b.v).degreeTail
  let I := b.orderedCount b.v one
  let V : PTm 2 := monus (two + Syn.shift B) (succ (succ g_ord))
  have hmax := OrderProgram.enlarged_maximal (p := p) ord
  have hmax_below := ClassTable.maximal_of_all (b := b) hmax.test
  have hideal : fullIdeal b.E b.A b.d ∈ theory D x := by
    have ho := hmax.data
    ipra_derive [ho]
    exact order_ideal ho
  have hvalid := ordered_valid hmax.data hideal (of_derivation .nil (le_refl _)) hmax_below b.v
  have hcut := ordered_cut (M := D) (x := x) b b.v
  have hcopies := ordered_degree_copies hmax.data hvalid
  have hrow_info : ∀ i, lt i I ∈ theory D x →
      prime (succ (succ (inst2 g_ord i (var 0)))) ∈ theory D x ∧
      le (succ (succ (inst2 g_ord i (var 0)))) (pw two L) ∈ theory D x ∧
      lt (inst2 g_ord i (var 0)) N ∈ theory D x ∧
      ((b.orderedRows b.v).modulus i ≐ succ (succ (inst2 g_ord i (var 0)))) ∈ theory D x ∧
      ((b.orderedRows b.v).degree i ≐ (b.orderedRows b.v).modulus i) ∈ theory D x ∧
      PrimeKernel D x qE.E p.d ((b.orderedRows b.v).modulus i) ((b.orderedRows b.v).left i) := by
    intro i hi
    have hj : lt i (b.orderedCount b.v two) ∈ theory D x := by
      ipra_derive [hi, hcut]; exact lt_of_lt_of_le hi hcut
    have hk := ordered_inside hj
    have hdeg := ordered_degree hmax.data hvalid hj
    obtain ⟨_, hsame, _⟩ := (ordered_first_iff hmax.data hk).mp hi
    have hmod : ((b.orderedRows b.v).modulus i ≐ succ (succ (inst2 g_ord i (var 0)))) ∈ theory D x := by
      ipra_derive [hsame, hdeg]; exact hsame.eqSymm.eqTrans hdeg
    have hsmall_mem := ordered_small hmax.data hvalid hi
    obtain ⟨hp, hple⟩ := GeneratedModels.mem_and_iff.mp hsmall_mem
    have hslot : lt (inst2 g_ord i (var 0)) N ∈ theory D x := by
      ipra_derive [hp, hL, hple, hN]; exact slot_lt_of_prime_le_pow_two hp hL hple hN
    have hker := (ordered_list hmax.data b.v).kernel i hk
    exact ⟨hp, hple, hslot, hmod, hsame, hker⟩
  have hV_iff : ∀ t, WeightedSelection.selected D x V t (var 0) ↔
      le (two + B) (succ (succ (inst2 g_ord t (var 0)))) ∈ theory D x := fun t => by
    unfold WeightedSelection.selected
    change (inst2 V t (var 0) ≐ zero) ∈ theory D x ↔
      (monus (two + B) (succ (succ (inst2 g_ord t (var 0)))) ≐ zero) ∈ theory D x
    rw [subst_degreeTail_keep (b := b) B t]
  exact orderProgram_euler_lower_natEuler p V Sel g_ord (L := L) (B := B) (N := N) (y := y) (mult := mult)
    ord
    (fun t ht hge => by
      obtain ⟨_, _, _, hmod, _, _⟩ := hrow_info t ht
      exact (hV_iff t).mpr (by ipra_derive [hge, hmod]; exact le_congr (.eqRefl _) hmod hge))
    (fun i hi => by
      obtain ⟨_, _, hslot, _, _, _⟩ := hrow_info i hi
      ipra_derive [hslot]; exact le_of_lt hslot)
    (fun i hi hselV => by
      obtain ⟨hp, _, hslot, hmod, hsame, hker⟩ := hrow_info i hi
      have hge := (hV_iff i).mp hselV
      refine ⟨hslot, hsel i hi hp hge hmod hsame hker, ?_⟩
      exact of_derivation .nil (by
        simp only [natEulerTable, inst2, Syn.subst_var, Matrix.cons_val_zero]
        exact .eqRefl _))
    (fun j hj _ => by
      have hjbv : lt j b.v ∈ theory D x := by
        ipra_derive [hj, hN]
        have h1 : _ ⊢[PRAAx] lt j (two + N) := lt_of_lt_of_le hj (le_add_left N two)
        exact lt_congr (.eqRefl j) hN h1
      have hcap2 := hcopies.cap j hjbv
      have hpref : le (count g_ord I (var 0) j) (count g_ord (b.orderedCount b.v two) (var 0) j) ∈ theory D x := by
        ipra_derive [hcut]; exact count_prefix g_ord (var 0) j hcut
      ipra_derive [hpref, hcap2, hmult]
      exact le_trans hpref (le_trans hcap2 hmult))

/-- Cutoff-independent kernel specialization of `orderProgram_auto_natEuler_lower`.
The Frobenius hypothesis depends only on `p.enlarged`, `B`, `Sel`, and `y` — not on
`L`, `b`, `orderedRows`, or `orderedCount`. -/
theorem orderProgram_kernel_natEuler_lower {D : PRAModel} {x : D.V}
    (p : OrderProgram) (Sel : PTm 2) {L B N y mult : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory D x)
    (hL : le two L ∈ theory D x)
    (hN : (two + N ≐ pw two L) ∈ theory D x)
    (hmult : le p.d mult ∈ theory D x)
    (hsel : ∀ (j m T : PTm 1),
      (m ≐ succ (succ j)) ∈ theory D x →
      prime (succ (succ j)) ∈ theory D x →
      le (two + B) (succ (succ j)) ∈ theory D x →
      PrimeKernel D x p.enlarged.E p.d m T →
      (kernelDegree p.enlarged.E (RationalMatrixAlgebra.identityMat p.d) p.d T m ≐ m) ∈ theory D x →
      selected D x Sel j y) :
    le (L * pw (denominator natEulerTable N y) mult)
       (lowerCoefficient p.enlarged.e p.d p.enlarged.D B *
          pw (weight natEulerTable Sel N y) mult) ∈ theory D x :=
  orderProgram_auto_natEuler_lower p Sel ord hL hN hmult
    (fun i _ hp hge hmod hsame hker =>
      hsel (inst2 _ i (var 0)) _ _ hmod hp hge hker hsame)

-- ============================================================================
-- Section 3: Selector helpers and quadratic-twist window/shell bridges
-- ============================================================================

/-- Selecting a prime `j + 2` in `modOnePrimeSelector` from `j + 2 ≡ 1 (mod q)`. -/
theorem selected_modOnePrimeSelector_of_rem {D : PRAModel} {x : D.V} {j q : PTm 1}
    (hp : prime (succ (succ j)) ∈ theory D x)
    (hrem : (rem (succ (succ j)) q ≐ rem one q) ∈ theory D x) :
    selected D x modOnePrimeSelector j q :=
  (selected_modOnePrimeSelector_iff j q).mpr
    ⟨by ipra_derive [hp]; exact isP_of_prime hp, hrem⟩

/-- Selecting a prime `j + 2 ≥ 2 + B` in `quadSplitPrimeSelector` when `d ≤ B + 1`,
discharging `gcd (j + 2) d ≐ 1` automatically. -/
theorem selected_quadSplitPrimeSelector_of_frob {D : PRAModel} {x : D.V} {j d q B : PTm 1}
    (hp : prime (succ (succ j)) ∈ theory D x)
    (hd : prime d ∈ theory D x)
    (hdB : le d (succ B) ∈ theory D x)
    (hge : le (two + B) (succ (succ j)) ∈ theory D x)
    (hrem : (rem (succ (succ j)) q ≐ rem one q) ∈ theory D x)
    (hrb : (rb d (succ (succ j)) ≐ one) ∈ theory D x) :
    selected D x quadSplitPrimeSelector j (pairT d q) := by
  have hcop : (gcd (succ (succ j)) d ≐ one) ∈ theory D x := by
    ipra_derive [hp, hd, hdB, hge]
    let Δ : List (Fm PTm 1) := [prime (succ (succ j)), prime d, le d (succ B), le (two + B) (succ (succ j))]
    have hlt_dp : Δ ⊢[PRAAx] lt d (succ (succ j)) :=
      le_trans (le_congr (by ipra_ring : Δ ⊢[PRAAx] d + one ≐ succ d)
          (by ipra_ring : Δ ⊢[PRAAx] succ B + one ≐ two + B)
          (add_le_add_right one hdB)) hge
    have hg1 : Δ ⊢[PRAAx] dvd (gcd (succ (succ j)) d) (succ (succ j)) :=
      (Gcd.gcd_dvd_all (succ (succ j)) d).andE₁
    have hg2 : Δ ⊢[PRAAx] dvd (gcd (succ (succ j)) d) d :=
      (Gcd.gcd_dvd_all (succ (succ j)) d).andE₂
    let g := gcd (succ (succ j)) d
    refine .orE (zero_or_succ g) ?_ ?_
    · have hd0 : ((g ≐ zero) :: Δ) ⊢[PRAAx] d ≐ zero :=
        (Division.rem_by_zero d).eqSymm.eqTrans
          ((congrAp2 remF (.eqRefl d) Prf.hyp0.eqSymm).eqTrans hg2.wk)
      exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl _) hd0 hd.wk.andE₁) (zero_le _)))
    · refine .orE (zero_or_succ (pred g)) ?_ ?_
      · exact Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
      · let Δ' := (pred g ≐ succ (pred (pred g))) :: (g ≐ succ (pred g)) :: Δ
        have h2g : Δ' ⊢[PRAAx] le two g :=
          le_congr (.eqRefl two) (Prf.hyp1.eqTrans (congrSucc Prf.hyp0)).eqSymm
            ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
        have hgd : Δ' ⊢[PRAAx] g ≐ d := prime_eq_of_dvd hd.wk.wk h2g hg2.wk.wk
        have hd_eq_p : Δ' ⊢[PRAAx] d ≐ succ (succ j) :=
          prime_eq_of_dvd hp.wk.wk hd.wk.wk.andE₁
            ((congrAp2 remF (.eqRefl _) hgd.eqSymm).eqTrans hg1.wk.wk)
        have hlt_self : Δ' ⊢[PRAAx] lt d d := le_congr (.eqRefl _) hd_eq_p.eqSymm hlt_dp.wk.wk
        exact lt_irrefl d _ hlt_self
  exact (selected_quadSplitPrimeSelector_iff j d q).mpr
    ⟨by ipra_derive [hp]; exact isP_of_prime hp, hrem, hcop, hrb⟩

/-- Single-window quadratic-twist layer bound from a cyclotomic `OrderProgram`
with exact `lowerCoefficient` (no `succ` slack and no auxiliary projection witnesses). -/
theorem quadTwist_singleWindow_of_cyclotomicOrder {D : PRAModel} {x : D.V}
    (p : OrderProgram) {X Y E₀ E₁ M q d B : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hq : le one q ∈ theory D x) (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hE₀₁ : le E₀ E₁ ∈ theory D x)
    (h1M : le (pw two E₁) (succ M) ∈ theory D x) (hMY : le M Y ∈ theory D x)
    (hdoub :
      let A₁ := lowerCoefficient p.enlarged.e p.d p.enlarged.D B
      le (two * ((A₁ * pw two (phi q)) * (A₁ * pw two (phi q)) *
          modOneMertensConst q * modOneMertensConst q * E₀ * quadTwistMertensConst q d * E₀))
        E₁ ∈ theory D x)
    (ord : orderData p.E p.e p.d p.D ∈ theory D x)
    (hdeg : le p.d (phi q) ∈ theory D x)
    (hrem :
      let qE := p.enlarged
      let b := lowerTable qE.E qE.e qE.d qE.D (pw two E₁)
      let I := b.orderedCount b.v one
      ∀ i, lt i I ∈ theory D x →
        le (two + B) ((b.orderedRows b.v).modulus i) ∈ theory D x →
        (rem ((b.orderedRows b.v).modulus i) q ≐ rem one q) ∈ theory D x) :
    le (pw two (monus (pw two (pred E₀)) one * E₀ * width X Y M))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x := by
  have hE₁ : le two E₁ ∈ theory D x := by ipra_derive [hE₀, hE₀₁]; exact le_trans hE₀ hE₀₁
  have hN : (two + inst2 dyadicEulerSchedule zero E₁ ≐ pw two E₁) ∈ theory D x := by
    ipra_derive [hE₁]
    exact (two_add_dyadicEulerSchedule (k := zero) hE₁).eqTrans
      (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) (add_zero E₁))
  have hlow := orderProgram_auto_natEuler_lower p modOnePrimeSelector
    (L := E₁) (B := B) (N := inst2 dyadicEulerSchedule zero E₁) (y := q) (mult := phi q)
    ord hE₁ hN hdeg
    (fun i hi hp hge hmod _ _ =>
      selected_modOnePrimeSelector_of_rem hp (by
        have hr := hrem i hi (by ipra_derive [hge, hmod]; exact le_congr (.eqRefl _) hmod.eqSymm hge)
        ipra_derive [hr, hmod]
        exact (congrAp2 remF hmod.eqSymm (.eqRefl q)).eqTrans hr))
  exact quadTwist_singleWindow_le_layers
    (A₁ := lowerCoefficient p.enlarged.e p.d p.enlarged.D B)
    hx hxy hq hd hodd hcop hE₀ hE₀₁ h1M hMY
    (of_derivation .nil (lowerCoefficient_ge_one p.enlarged.e p.d p.enlarged.D B))
    hdoub hlow

/-- Cutoff-independent kernel specialization of `quadTwist_singleWindow_of_cyclotomicOrder`. -/
theorem quadTwist_singleWindow_of_cyclotomicKernel {D : PRAModel} {x : D.V}
    (p : OrderProgram) {X Y E₀ E₁ M q d B : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hq : le one q ∈ theory D x) (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hE₀₁ : le E₀ E₁ ∈ theory D x)
    (h1M : le (pw two E₁) (succ M) ∈ theory D x) (hMY : le M Y ∈ theory D x)
    (hdoub :
      let A₁ := lowerCoefficient p.enlarged.e p.d p.enlarged.D B
      le (two * ((A₁ * pw two (phi q)) * (A₁ * pw two (phi q)) *
          modOneMertensConst q * modOneMertensConst q * E₀ * quadTwistMertensConst q d * E₀))
        E₁ ∈ theory D x)
    (ord : orderData p.E p.e p.d p.D ∈ theory D x)
    (hdeg : le p.d (phi q) ∈ theory D x)
    (hrem : ∀ m T, prime m ∈ theory D x → le (two + B) m ∈ theory D x →
      PrimeKernel D x p.enlarged.E p.d m T →
      (kernelDegree p.enlarged.E (RationalMatrixAlgebra.identityMat p.d) p.d T m ≐ m) ∈ theory D x →
      (rem m q ≐ rem one q) ∈ theory D x) :
    le (pw two (monus (pw two (pred E₀)) one * E₀ * width X Y M))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x :=
  quadTwist_singleWindow_of_cyclotomicOrder p hx hxy hq hd hodd hcop hE₀ hE₀₁ h1M hMY hdoub ord hdeg
    (fun i hi hge => by
      have hmax := OrderProgram.enlarged_maximal (p := p) ord
      let qE := p.enlarged
      let b := lowerTable qE.E qE.e qE.d qE.D (pw two E₁)
      have hj : lt i (b.orderedCount b.v two) ∈ theory D x := by
        have hcut := ordered_cut (M := D) (x := x) b b.v
        ipra_derive [hi, hcut]; exact lt_of_lt_of_le hi hcut
      have hk := ordered_inside hj
      have hpm := (ordered_list hmax.data b.v).modulus i hk
      have hker := (ordered_list hmax.data b.v).kernel i hk
      obtain ⟨_, hsame, _⟩ := (ordered_first_iff hmax.data hk).mp hi
      exact hrem _ _ hpm hge hker hsame)

/-- Geometric-shell quadratic-twist layer bound from two `OrderProgram`s with exact
`lowerCoefficient` (no `succ` slack and no auxiliary projection witnesses). -/
theorem quadTwist_geomShell_of_numberFieldOrders {D : PRAModel} {x : D.V}
    (p_H p_S : OrderProgram) {X Y E₀ S q d B_H B_S : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hq : le one q ∈ theory D x) (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (ord_H : orderData p_H.E p_H.e p_H.d p_H.D ∈ theory D x)
    (ord_S : orderData p_S.E p_S.e p_S.d p_S.D ∈ theory D x)
    (hdeg_H : le p_H.d (phi q) ∈ theory D x)
    (hdeg_S : le p_S.d (two * phi q) ∈ theory D x)
    (hSY :
      let A₀ := lowerCoefficient p_S.enlarged.e p_S.d p_S.enlarged.D B_S
      let A₁ := lowerCoefficient p_H.enlarged.e p_H.d p_H.enlarged.D B_H * pw two (phi q)
      let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
      le (pw two (E₀ * pw R S)) (succ Y) ∈ theory D x)
    (sel_H :
      let A₀ := lowerCoefficient p_S.enlarged.e p_S.d p_S.enlarged.D B_S
      let A₁ := lowerCoefficient p_H.enlarged.e p_H.d p_H.enlarged.D B_H * pw two (phi q)
      let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
      ∀ k, le k S ∈ theory D x →
        let qE := p_H.enlarged
        let b := lowerTable qE.E qE.e qE.d qE.D (pw two (E₀ * pw R k))
        let g_ord := (b.orderedRows b.v).degreeTail
        let I := b.orderedCount b.v one
        ∀ i, lt i I ∈ theory D x →
          prime (succ (succ (inst2 g_ord i (var 0)))) ∈ theory D x →
          le (two + B_H) (succ (succ (inst2 g_ord i (var 0)))) ∈ theory D x →
          ((b.orderedRows b.v).modulus i ≐ succ (succ (inst2 g_ord i (var 0)))) ∈ theory D x →
          ((b.orderedRows b.v).degree i ≐ (b.orderedRows b.v).modulus i) ∈ theory D x →
          PrimeKernel D x qE.E p_H.d ((b.orderedRows b.v).modulus i) ((b.orderedRows b.v).left i) →
          selected D x modOnePrimeSelector (inst2 g_ord i (var 0)) q)
    (sel_S :
      let A₀ := lowerCoefficient p_S.enlarged.e p_S.d p_S.enlarged.D B_S
      let A₁ := lowerCoefficient p_H.enlarged.e p_H.d p_H.enlarged.D B_H * pw two (phi q)
      let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
      ∀ k, le k S ∈ theory D x →
        let qE := p_S.enlarged
        let b := lowerTable qE.E qE.e qE.d qE.D (pw two (E₀ * pw R k))
        let g_ord := (b.orderedRows b.v).degreeTail
        let I := b.orderedCount b.v one
        ∀ i, lt i I ∈ theory D x →
          prime (succ (succ (inst2 g_ord i (var 0)))) ∈ theory D x →
          le (two + B_S) (succ (succ (inst2 g_ord i (var 0)))) ∈ theory D x →
          ((b.orderedRows b.v).modulus i ≐ succ (succ (inst2 g_ord i (var 0)))) ∈ theory D x →
          ((b.orderedRows b.v).degree i ≐ (b.orderedRows b.v).modulus i) ∈ theory D x →
          PrimeKernel D x qE.E p_S.d ((b.orderedRows b.v).modulus i) ((b.orderedRows b.v).left i) →
          selected D x quadSplitPrimeSelector (inst2 g_ord i (var 0)) (pairT d q)) :
    let A₀ := lowerCoefficient p_S.enlarged.e p_S.d p_S.enlarged.D B_S
    let A₁ := lowerCoefficient p_H.enlarged.e p_H.d p_H.enlarged.D B_H * pw two (phi q)
    le (pw two (geomShellGainSum X Y E₀
          (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)) S))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x := by
  intro A₀ A₁
  let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
  have hA₀ : le one A₀ ∈ theory D x :=
    of_derivation .nil (lowerCoefficient_ge_one p_S.enlarged.e p_S.d p_S.enlarged.D B_S)
  have hA₁ : le one A₁ ∈ theory D x :=
    of_derivation .nil (le_congr (one_mul one) (.eqRefl _)
      (Common.mul_le_mul (lowerCoefficient_ge_one p_H.enlarged.e p_H.d p_H.enlarged.D B_H)
        (pw_one_le (le_succ_self one) (phi q))))
  have hB₀ : le one (modOneMertensConst q) ∈ theory D x := by
    ipra_derive [hq]; exact coprimeMertensConst_ge_one hq (AnalyticNumberTheory.Order.phi_positive hq)
  have hB₁ : le one (quadTwistMertensConst q d) ∈ theory D x := by
    ipra_derive [hq, hd]; exact quadTwistMertensConst_ge_one hq hd
  have hR : le two R ∈ theory D x := by
    ipra_derive [hA₀, hA₁, hB₀, hB₁]; exact autoGeomRatio_ge_two hA₀ hA₁ hB₀ hB₁
  have hLk_and_Nk : ∀ k, le two (E₀ * pw R k) ∈ theory D x ∧
      (two + inst2 geomEulerSchedule k (pairT E₀ R) ≐ pw two (E₀ * pw R k)) ∈ theory D x := fun k => by
    have hL : le two (E₀ * pw R k) ∈ theory D x := by
      ipra_derive [hE₀, hR]
      exact le_congr (Common.mul_one_right two) (.eqRefl _)
        (Common.mul_le_mul hE₀ (pw_one_le (le_trans (le_succ_self one) hR) k))
    have hN : (two + inst2 geomEulerSchedule k (pairT E₀ R) ≐ pw two (E₀ * pw R k)) ∈ theory D x := by
      ipra_derive [hE₀, hR]; exact two_add_geomEulerSchedule hE₀ hR
    exact ⟨hL, hN⟩
  refine quadTwist_geomShell_le_layers (A₀ := A₀) (A₁ := A₁) hx hxy hq hd hodd hcop hE₀ hA₀ hA₁ hSY ?_ ?_
  · intro k hk
    obtain ⟨hLk, hNk⟩ := hLk_and_Nk k
    have hlow := orderProgram_auto_natEuler_lower p_H modOnePrimeSelector
      (L := E₀ * pw R k) (B := B_H) (N := inst2 geomEulerSchedule k (pairT E₀ R))
      (y := q) (mult := phi q) ord_H hLk hNk hdeg_H (sel_H k hk)
    ipra_derive [hd, hlow]
    exact low_copModOne_of_low_modOne hd hlow
  · intro k hk
    obtain ⟨hLk, hNk⟩ := hLk_and_Nk k
    exact orderProgram_auto_natEuler_lower p_S quadSplitPrimeSelector
      (L := E₀ * pw R k) (B := B_S) (N := inst2 geomEulerSchedule k (pairT E₀ R))
      (y := pairT d q) (mult := two * phi q) ord_S hLk hNk hdeg_S (sel_S k hk)

/-- Fully cutoff-independent geometric-shell quadratic-twist layer bound from two
number-field `OrderProgram`s with Frobenius splitting hypotheses. Requires no `∀ k ≤ S`
quantification and discharges `gcd p d ≐ 1` automatically from `d ≤ B_S + 1`. -/
theorem quadTwist_geomShell_of_frobSplitting {D : PRAModel} {x : D.V}
    (p_H p_S : OrderProgram) {X Y E₀ S q d B_H B_S : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hq : le one q ∈ theory D x) (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hdB : le d (succ B_S) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (ord_H : orderData p_H.E p_H.e p_H.d p_H.D ∈ theory D x)
    (ord_S : orderData p_S.E p_S.e p_S.d p_S.D ∈ theory D x)
    (hdeg_H : le p_H.d (phi q) ∈ theory D x)
    (hdeg_S : le p_S.d (two * phi q) ∈ theory D x)
    (hSY :
      let A₀ := lowerCoefficient p_S.enlarged.e p_S.d p_S.enlarged.D B_S
      let A₁ := lowerCoefficient p_H.enlarged.e p_H.d p_H.enlarged.D B_H * pw two (phi q)
      let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
      le (pw two (E₀ * pw R S)) (succ Y) ∈ theory D x)
    (frob_H : ∀ m T, prime m ∈ theory D x → le (two + B_H) m ∈ theory D x →
      PrimeKernel D x p_H.enlarged.E p_H.d m T →
      (kernelDegree p_H.enlarged.E (RationalMatrixAlgebra.identityMat p_H.d) p_H.d T m ≐ m) ∈ theory D x →
      (rem m q ≐ rem one q) ∈ theory D x)
    (frob_S : ∀ m T, prime m ∈ theory D x → le (two + B_S) m ∈ theory D x →
      PrimeKernel D x p_S.enlarged.E p_S.d m T →
      (kernelDegree p_S.enlarged.E (RationalMatrixAlgebra.identityMat p_S.d) p_S.d T m ≐ m) ∈ theory D x →
      (rem m q ≐ rem one q) ∈ theory D x ∧ (rb d m ≐ one) ∈ theory D x) :
    let A₀ := lowerCoefficient p_S.enlarged.e p_S.d p_S.enlarged.D B_S
    let A₁ := lowerCoefficient p_H.enlarged.e p_H.d p_H.enlarged.D B_H * pw two (phi q)
    le (pw two (geomShellGainSum X Y E₀
          (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)) S))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x :=
  quadTwist_geomShell_of_numberFieldOrders p_H p_S hx hxy hq hd hodd hcop hE₀
    ord_H ord_S hdeg_H hdeg_S hSY
    (fun k _ i _ hp hge hmod hsame hker => by
      let qE := p_H.enlarged
      let A₀ := lowerCoefficient p_S.enlarged.e p_S.d p_S.enlarged.D B_S
      let A₁ := lowerCoefficient p_H.enlarged.e p_H.d p_H.enlarged.D B_H * pw two (phi q)
      let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
      let b := lowerTable qE.E qE.e qE.d qE.D (pw two (E₀ * pw R k))
      let m := (b.orderedRows b.v).modulus i
      let T := (b.orderedRows b.v).left i
      have hpm : prime m ∈ theory D x := by
        ipra_derive [hp, hmod]; exact Valuation.prime_congr hmod.eqSymm hp
      have hgem : le (two + B_H) m ∈ theory D x := by
        ipra_derive [hge, hmod]; exact le_congr (.eqRefl _) hmod.eqSymm hge
      have hrem := frob_H m T hpm hgem hker hsame
      exact selected_modOnePrimeSelector_of_rem hp (by
        ipra_derive [hrem, hmod]; exact (congrAp2 remF hmod.eqSymm (.eqRefl q)).eqTrans hrem))
    (fun k _ i _ hp hge hmod hsame hker => by
      let qE := p_S.enlarged
      let A₀ := lowerCoefficient p_S.enlarged.e p_S.d p_S.enlarged.D B_S
      let A₁ := lowerCoefficient p_H.enlarged.e p_H.d p_H.enlarged.D B_H * pw two (phi q)
      let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
      let b := lowerTable qE.E qE.e qE.d qE.D (pw two (E₀ * pw R k))
      let m := (b.orderedRows b.v).modulus i
      let T := (b.orderedRows b.v).left i
      have hpm : prime m ∈ theory D x := by
        ipra_derive [hp, hmod]; exact Valuation.prime_congr hmod.eqSymm hp
      have hgem : le (two + B_S) m ∈ theory D x := by
        ipra_derive [hge, hmod]; exact le_congr (.eqRefl _) hmod.eqSymm hge
      obtain ⟨hrem, hrb⟩ := frob_S m T hpm hgem hker hsame
      exact selected_quadSplitPrimeSelector_of_frob hp hd hdB hge
        (by ipra_derive [hrem, hmod]; exact (congrAp2 remF hmod.eqSymm (.eqRefl q)).eqTrans hrem)
        (by
          ipra_derive [hrb, hmod]
          unfold rb BoundedReflection.exB BoundedReflection.allB
          exact (congrMonus (.eqRefl one)
            (congrAp2 (prodF _) (.eqRefl d) (Common.congrPairT (.eqRefl d) hmod.eqSymm))).eqTrans hrb))

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
