import IPRADerivations.DiophantineNumberTheory.SquareArea
import IPRADerivations.Geometry.HypercubeSplit
import IPRADerivations.Combinatorics.Bell
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Core.OrderCertificates

/-!
# Reduced states of the continued fraction of `√D`

Packet: `diophantine-number-theory/pell_ipra_2026-11-15`, Section "A finite continued-fraction theory",
Lemma `lem:reduced` (closure). Let `a = ⌊√D⌋` with `D` not a square, i.e. `a² < D < (a + 1)²`. A reduced
state is a pair `(m, d)` with (all comparisons with the irrational `s = √D` cleared into integer squares)
  `m ≤ a`, `1 ≤ d ≤ 2a`, `m² ≤ D`, `d ∣ D − m²`, `D < (d + m)²` (`s − m < d`), `(d ∸ m)² < D` (`d < s + m`).
Its digit and successor are `c = ⌊(a + m)/d⌋`, `m' = dc − m`, `d' = (D − m'²)/d` (`eq:cfstep`).

* `step_closure` (`lem:reduced`, closure): the successor of a reduced state is reduced, and the step is
  exact: `d c = m' + m` and `D = m'² + d d'` (no truncation occurs);
* `start_reduced`: from `(m₀, d₀) = (0, 1)` the step gives `c₀ = a`, `(m₁, d₁) = (a, D − a²)`, which is
  reduced, again with exact step equations.
* `pred_recover`, `step_injective` (`lem:reduced`, injectivity): a reduced state is recovered from its
  successor, `m = a − ((a + m') mod d)` and `d = (D − m'²)/d'`, so the step is injective on reduced states.

The proof follows the packet with `t = (a + m) mod d`: `c ≥ 1` (since `d ≤ a + m`), `t ≤ a`,
`m' = a − t ≤ a`, `d ∣ D − m'²` with quotient `e + 2cm − dc²`, and the two new boundary inequalities
are `d < d' + 2m'` and `d' < d + 2m'`, obtained from `d ∸ m' ≤ m` and `d + m' ≥ a + 1`.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.PellCFStep

open_ipra exports
open LeanProofs.IPRA.Geometry.HypercubeSplit (le_cancel_pos)
open LeanProofs.IPRA.Combinatorics.Binomial (quo_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Order helpers -/

alias lt_of_sq_lt := Common.lt_of_sq_lt

alias le_of_lt_succ' := Common.le_of_lt_succ

alias pos_of_le_one := Common.pos_of_one_le

alias one_le_of_pos := Common.one_le_of_pos

/-- `a ≤ b + (a ∸ b)`. -/
alias le_add_monus_l := LeanProofs.IPRA.Common.le_add_monus

/-- `x ≤ a` gives `x² < D` when `a² < D`. -/
theorem sq_lt_of_le {x a D : PTm n} (hA : Γ ⊢[PRAAx] lt (a * a) D) (h : Γ ⊢[PRAAx] le x a) :
    Γ ⊢[PRAAx] lt (x * x) D :=
  lt_of_le_of_lt (le_mul_mono h h) hA

/-- `D < (a + 1)²` and `y² < D` give `y ≤ a`. -/
theorem le_of_sq_lt {y a D : PTm n} (hB : Γ ⊢[PRAAx] lt D (succ a * succ a)) (h : Γ ⊢[PRAAx] lt (y * y) D) :
    Γ ⊢[PRAAx] le y a :=
  le_of_lt_succ' (lt_of_sq_lt (lt_of_lt_of_le h (le_of_lt hB)))

/-- `a + 1 ≤ y` gives `D < y²` when `D < (a + 1)²`. -/
theorem lt_sq_of_ge {y a D : PTm n} (hB : Γ ⊢[PRAAx] lt D (succ a * succ a)) (h : Γ ⊢[PRAAx] le (succ a) y) :
    Γ ⊢[PRAAx] lt D (y * y) :=
  lt_of_lt_of_le hB (le_mul_mono h h)

/-- The quotient and remainder by a positive `d`: `a = c d + t`, `t < d`. -/
theorem div_split (x : PTm n) {d : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] (quo x d * d + rem x d ≐ x) ⋏ lt (rem x d) d := by
  have div := div_mod_at (x := x) hd
  exact .andI ((Prf.andE₁ div).eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))).eqSymm (Prf.andE₂ div)

/-! ## Reduced states -/

/-- `(m, d)` is reduced for `D`, `a`. -/
abbrev Red (D a m d : PTm n) : Fm PTm n :=
  le m a ⋏ (le one d ⋏ (le d (two * a) ⋏ (le (m * m) D ⋏ (dvd d (monus D (m * m)) ⋏
    (lt D ((d + m) * (d + m)) ⋏ lt (monus d m * monus d m) D)))))

/-- The digit `c = ⌊(a + m)/d⌋`. -/
abbrev cD (a m d : PTm n) : PTm n := quo (a + m) d
/-- `m' = d c − m`. -/
abbrev mS (a m d : PTm n) : PTm n := monus (d * cD a m d) m
/-- `d' = (D − m'²)/d`. -/
abbrev dS (D a m d : PTm n) : PTm n := quo (monus D (mS a m d * mS a m d)) d

section Closure

variable {D a m d : PTm n}

/-- `lem:reduced` (closure): the successor of a reduced state is reduced, with exact step equations. -/
theorem step_closure (hA : Γ ⊢[PRAAx] lt (a * a) D) (hB : Γ ⊢[PRAAx] lt D (succ a * succ a))
    (hR : Γ ⊢[PRAAx] Red D a m d) :
    Γ ⊢[PRAAx] Red D a (mS a m d) (dS D a m d) ⋏
      ((d * cD a m d ≐ mS a m d + m) ⋏ (D ≐ mS a m d * mS a m d + d * dS D a m d)) := by
  have hm := Prf.andE₁ hR
  have hd1 := Prf.andE₁ (Prf.andE₂ hR)
  have hmD := Prf.andE₁ (Prf.andE₂ (Prf.andE₂ (Prf.andE₂ hR)))
  have hdv := Prf.andE₁ (Prf.andE₂ (Prf.andE₂ (Prf.andE₂ (Prf.andE₂ hR))))
  have hR2 := Prf.andE₂ (Prf.andE₂ (Prf.andE₂ (Prf.andE₂ (Prf.andE₂ (Prf.andE₂ hR)))))
  have hd := pos_of_le_one hd1
  -- `D = m² + d e`.
  have De : Γ ⊢[PRAAx] D ≐ m * m + d * quo (monus D (m * m)) d :=
    (eq_add_of_le hmD).eqTrans (congrAdd (.eqRefl _) (DiophantineNumberTheory.Coprime.eq_of_dvd' hd hdv))
  -- `a + m = c d + t`, `t < d`.
  have dv := div_split (a + m) hd
  have eDiv := Prf.andE₁ dv
  have htd := Prf.andE₂ dv
  -- `d ≤ a + m`.
  have hdam : Γ ⊢[PRAAx] le d (a + m) := by
    have u : Γ ⊢[PRAAx] le (monus d m) a := le_of_sq_lt hB hR2
    refine le_trans (le_add_monus_l d m) ?_
    exact le_congr (add_comm _ _) (.eqRefl _) (add_le_add_right m u)
  -- `c ≥ 1`.
  have hc : Γ ⊢[PRAAx] cD a m d ≐ succ (pred (cD a m d)) := by
    refine .orE (zero_or_succ (cD a m d)) ?_ Prf.hyp0
    ipra_branch hc0 with [eDiv, hdam, htd]
    refine le_lt_absurd _ hdam (lt_congr ?_ (.eqRefl _) htd)
    ipra_lc natEq eDiv - 𝔞 d * natEq hc0
  -- `d + t ≤ a + m`.
  have hdt : Γ ⊢[PRAAx] le (rem (a + m) d + d) (a + m) := by
    ipra_le 𝔞 (pred (cD a m d)) * 𝔞 d with -natEq eDiv + 𝔞 d * natEq hc
  -- `t ≤ a`.
  have hta : Γ ⊢[PRAAx] le (rem (a + m) d) a := by
    refine .orE (le_total d m) (le_trans (le_of_lt htd.wk) (le_trans Prf.hyp0 hm.wk)) ?_
    ipra_branch hmd with [hdt]
    ipra_le sl hdt + sl hmd
  -- `m' = a − t` and `d c = m' + m`.
  have eA := eq_add_of_le hta
  have hdc : Γ ⊢[PRAAx] d * cD a m d ≐ monus a (rem (a + m) d) + m := by
    ipra_lc natEq eDiv + natEq eA
  have hmS : Γ ⊢[PRAAx] mS a m d ≐ monus a (rem (a + m) d) :=
    (congrMonus hdc (.eqRefl _)).eqTrans (add_monus _ _)
  have ex1 : Γ ⊢[PRAAx] d * cD a m d ≐ mS a m d + m := hdc.eqTrans (congrAdd hmS.eqSymm (.eqRefl _))
  have hmSa : Γ ⊢[PRAAx] le (mS a m d) a :=
    le_congr hmS.eqSymm (.eqRefl _) (le_of_eq_add (d := rem (a + m) d) (eA.eqTrans (add_comm _ _)))
  have hmSD : Γ ⊢[PRAAx] lt (mS a m d * mS a m d) D := sq_lt_of_le hA hmSa
  -- `D = m'² + d k'` with `k' = (e + 2cm) − d c²`.
  have hle : Γ ⊢[PRAAx] le (d * cD a m d * cD a m d)
      (quo (monus D (m * m)) d + two * cD a m d * m) :=
    le_cancel_pos hd (by
      ipra_le sl hmSD + 1 with -natEq De + (2 * 𝔞 m - 𝔞 d * 𝔞 (cD a m d) - 𝔞 (mS a m d) - 𝔞 m) * natEq ex1)
  have eK := eq_add_of_le hle
  have Dk : Γ ⊢[PRAAx] D ≐ mS a m d * mS a m d + d * monus (quo (monus D (m * m)) d + two * cD a m d * m)
      (d * cD a m d * cD a m d) := by
    ipra_lc natEq De + 𝔞 d * natEq eK + (𝔞 d * 𝔞 (cD a m d) + 𝔞 (mS a m d) + 𝔞 m - 2 * 𝔞 m) * natEq ex1
  have hdS : Γ ⊢[PRAAx] dS D a m d ≐ monus (quo (monus D (m * m)) d + two * cD a m d * m) (d * cD a m d * cD a m d) :=
    quo_of_eq hd ((congrMonus Dk (.eqRefl _)).eqTrans (add_monus' _ _))
  have ex2 : Γ ⊢[PRAAx] D ≐ mS a m d * mS a m d + d * dS D a m d := Dk.eqTrans (congrAdd (.eqRefl _) (congrMul (.eqRefl _) hdS.eqSymm))
  -- `d' ≥ 1`.
  have hdSp : Γ ⊢[PRAAx] dS D a m d ≐ succ (pred (dS D a m d)) := by
    refine .orE (zero_or_succ (dS D a m d)) ?_ Prf.hyp0
    ipra_branch hd0 with [ex2, hmSD]
    refine not_succ_le_self (mS a m d * mS a m d) _ (le_congr (.eqRefl _) ?_ hmSD)
    ipra_lc natEq ex2 + 𝔞 d * natEq hd0
  -- New `R1`: `d < d' + 2 m'`, hence `D < (d' + m')²`.
  have hR1' : Γ ⊢[PRAAx] lt D ((dS D a m d + mS a m d) * (dS D a m d + mS a m d)) := by
    have key : Γ ⊢[PRAAx] lt d (dS D a m d + two * mS a m d) := by
      refine .orE (le_total d (mS a m d)) ?_ ?_
      · ipra_branch hdm with [hdSp]
        ipra_le sl hdm + 𝔞 (pred (dS D a m d)) + 𝔞 (mS a m d) with natEq hdSp
      · ipra_branch hmd with [hA, hm, hc, ex1, ex2]
        have eu := eq_add_of_le hmd
        -- `u = d ∸ m' ≤ m`, so `u² < D`.
        have hu : (le (mS a m d) d :: Γ) ⊢[PRAAx] le (monus d (mS a m d)) m := by
          ipra_le 𝔞 (pred (cD a m d)) * 𝔞 d with -natEq ex1 + 𝔞 d * natEq hc + natEq eu
        have huD := sq_lt_of_le hA (le_trans hu hm)
        refine .orE (lt_or_le (monus d (mS a m d)) (mS a m d + dS D a m d)) ?_ ?_
        · ipra_branch hlt with [eu]
          ipra_le sl hlt with -natEq eu
        · ipra_branch hge with [ex2, eu, huD]
          exact le_lt_absurd _ (by
            ipra_le (𝔞 (monus d (mS a m d)) + 𝔞 (mS a m d)) * sl hge with -natEq ex2 - 𝔞 (dS D a m d) * natEq eu) huD
    ipra_le 𝔞 (dS D a m d) * sl key + 𝔞 (pred (dS D a m d)) with -natEq ex2 + natEq hdSp
  -- New `R2`: `d' < d + 2 m'` (from `D < (d + m')²`), hence `(d' ∸ m')² < D`.
  have hdm1 : Γ ⊢[PRAAx] le (succ a) (d + mS a m d) := by
    ipra_le sl htd with natEq hmS - natEq eA
  have hDdm : Γ ⊢[PRAAx] lt D ((d + mS a m d) * (d + mS a m d)) := lt_sq_of_ge hB hdm1
  have key2 : Γ ⊢[PRAAx] lt (dS D a m d) (d + two * mS a m d) := by
    refine .orE (lt_or_le (dS D a m d) (d + two * mS a m d)) Prf.hyp0 ?_
    ipra_branch hge with [ex2, hDdm]
    exact le_lt_absurd _ (by ipra_le 𝔞 d * sl hge with natEq ex2) hDdm
  have hR2' : Γ ⊢[PRAAx] lt (monus (dS D a m d) (mS a m d) * monus (dS D a m d) (mS a m d)) D := by
    refine .orE (le_total (dS D a m d) (mS a m d)) ?_ ?_
    · ipra_branch hz with [hA]
      exact lt_congr ((zero_mul _).eqSymm.eqTrans (congrMul hz.eqSymm hz.eqSymm)) (.eqRefl _)
        (lt_of_le_of_lt (zero_le _) (sq_lt_of_le hA (zero_le a)))
    · ipra_branch hmd with [hA, ex2, key2]
      have ev := eq_add_of_le hmd
      -- `v = d' ∸ m' < d + m'`.
      have hv : (le (mS a m d) (dS D a m d) :: Γ) ⊢[PRAAx]
          le (succ (monus (dS D a m d) (mS a m d))) (d + mS a m d) := by
        ipra_le sl key2 with natEq ev
      -- `v² + v ≤ (d + m') v ≤ D`.
      have hsum : (le (mS a m d) (dS D a m d) :: Γ) ⊢[PRAAx]
          le (monus (dS D a m d) (mS a m d) * monus (dS D a m d) (mS a m d) +
            monus (dS D a m d) (mS a m d)) D := by
        ipra_le 𝔞 (monus (dS D a m d) (mS a m d)) * sl hv + 𝔞 (mS a m d) * (sl hv + 1) with
          natEq ex2 + 𝔞 d * natEq ev
      refine .orE (zero_or_succ (monus (dS D a m d) (mS a m d))) ?_ ?_
      · ipra_branch hz with [hA]
        exact lt_congr ((zero_mul _).eqSymm.eqTrans (congrMul hz.eqSymm hz.eqSymm)) (.eqRefl _)
          (lt_of_le_of_lt (zero_le _) (sq_lt_of_le hA (zero_le a)))
      · ipra_branch hv1 with [hsum]
        ipra_le sl hsum + 𝔞 (pred (monus (dS D a m d) (mS a m d))) with natEq hv1
  -- Assembly.
  have hdS2 : Γ ⊢[PRAAx] le (dS D a m d) (two * a) := by
    have u := le_of_sq_lt hB hR2'
    refine le_trans (le_add_monus_l (dS D a m d) (mS a m d)) ?_
    exact le_congr (.eqRefl _) (by ipra_ring) (le_add_mono hmSa u)
  have hdvS : Γ ⊢[PRAAx] dvd (dS D a m d) (monus D (mS a m d * mS a m d)) := by
    refine DiophantineNumberTheory.Coprime.dvd_of_eq' hdSp (w := d) ?_
    exact (congrMonus ex2 (.eqRefl _)).eqTrans ((add_monus' _ _).eqTrans (mul_comm _ _))
  exact .andI (.andI hmSa (.andI (one_le_of_pos hdSp) (.andI hdS2 (.andI (le_of_lt hmSD) (.andI hdvS
    (.andI hR1' hR2')))))) (.andI ex1 ex2)

/-- `x ≤ y + z` gives `x ∸ y ≤ z`. -/
theorem monus_le_of_le_add {x y z : PTm n} (h : Γ ⊢[PRAAx] le x (y + z)) : Γ ⊢[PRAAx] le (monus x y) z :=
  Order.monus_le_of_le_add h

/-- Reducedness is invariant under provable equality of the state. -/
theorem Red_congr {m m' d d' : PTm n} (hm : Γ ⊢[PRAAx] m ≐ m') (hd : Γ ⊢[PRAAx] d ≐ d')
    (h : Γ ⊢[PRAAx] Red D a m d) : Γ ⊢[PRAAx] Red D a m' d' := by
  ipra_eqSubsts (Red (var 0) (var 1) (var 2) (var 3)) with [.eqRefl D, .eqRefl a, hm, hd] from h

/-- The start: from `(m₀, d₀) = (0, 1)` the step gives `c₀ = a`, `m₁ = a`, `d₁ = D − a²`, exactly, and
`(a, D − a²)` is reduced. -/
theorem start_reduced (hA : Γ ⊢[PRAAx] lt (a * a) D) (hB : Γ ⊢[PRAAx] lt D (succ a * succ a)) :
    Γ ⊢[PRAAx] Red D a (mS a zero one) (dS D a zero one) ⋏
      ((one * cD a zero one ≐ mS a zero one + zero) ⋏ (D ≐ mS a zero one * mS a zero one + one * dS D a zero one)) := by
  have one_pos : Γ ⊢[PRAAx] (one : PTm n) ≐ succ (pred one) := Common.succ_pos _
  have hc : Γ ⊢[PRAAx] cD a zero one ≐ a :=
    quo_of_eq one_pos (by ipra_ring)
  have hm : Γ ⊢[PRAAx] mS a zero one ≐ a :=
    (congrMonus (congrMul (.eqRefl _) hc) (.eqRefl _)).eqTrans ((monus_zero _).eqTrans (by ipra_ring))
  have eD := eq_add_of_le (le_of_lt hA)
  have hd : Γ ⊢[PRAAx] dS D a zero one ≐ monus D (a * a) :=
    quo_of_eq one_pos ((congrMonus (.eqRefl _) (congrMul hm hm)).eqTrans (by ipra_ring))
  have hd1 : Γ ⊢[PRAAx] le one (monus D (a * a)) := by ipra_le sl hA with -natEq eD
  have hd2 : Γ ⊢[PRAAx] le (monus D (a * a)) (two * a) := by ipra_le sl hB with natEq eD
  have R : Γ ⊢[PRAAx] Red D a a (monus D (a * a)) := by
    refine .andI (le_refl _) (.andI hd1 (.andI hd2 (.andI (le_of_lt hA) (.andI ?_ (.andI ?_ ?_)))))
    · exact DiophantineNumberTheory.Coprime.dvd_self' (pos_of_le_one hd1)
    · exact lt_sq_of_ge hB (le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right a hd1))
    · have u : Γ ⊢[PRAAx] le (monus (monus D (a * a)) a) a :=
        monus_le_of_le_add (le_congr (.eqRefl _) (by ipra_ring) hd2)
      exact sq_lt_of_le hA u
  refine .andI (Red_congr hm.eqSymm hd.eqSymm R) (.andI ?_ ?_)
  · exact (by ipra_ring : Γ ⊢[PRAAx] one * cD a zero one ≐ cD a zero one + zero).eqTrans
      (congrAdd (hc.eqTrans hm.eqSymm) (.eqRefl _))
  · have x := natEq eD; have y := natEq hm; have z := natEq hd
    ipra_lc x - (𝔞 (mS a zero one) + 𝔞 a) * y - z

/-- A reduced state is recovered from its successor: `m = a − ((a + m') mod d)`. -/
theorem pred_recover (hA : Γ ⊢[PRAAx] lt (a * a) D) (hB : Γ ⊢[PRAAx] lt D (succ a * succ a))
    (hR : Γ ⊢[PRAAx] Red D a m d) : Γ ⊢[PRAAx] m ≐ monus a (rem (a + mS a m d) d) := by
  have hm := Prf.andE₁ hR
  have hd := pos_of_le_one (Prf.andE₁ (Prf.andE₂ hR))
  have hR1 := Prf.andE₁ (Prf.andE₂ (Prf.andE₂ (Prf.andE₂ (Prf.andE₂ (Prf.andE₂ hR)))))
  have ex1 := Prf.andE₁ (Prf.andE₂ (step_closure hA hB hR))
  -- `a < d + m`, so `a ∸ m < d`.
  have had : Γ ⊢[PRAAx] lt a (d + m) := by
    refine .orE (lt_or_le a (d + m)) Prf.hyp0 ?_
    exact le_lt_absurd _ (le_of_lt (lt_of_le_of_lt (le_mul_mono Prf.hyp0 Prf.hyp0) hA.wk)) hR1.wk
  have eA := eq_add_of_le hm
  have hlt : Γ ⊢[PRAAx] lt (monus a m) d := by ipra_le sl had with natEq eA
  have q := Prf.andE₂ (BlockSum.qr_block (i := cD a m d) hd hlt)
  have e : Γ ⊢[PRAAx] a + mS a m d ≐ cD a m d * d + monus a m := by
    ipra_lc -natEq ex1 + natEq eA
  have r : Γ ⊢[PRAAx] rem (a + mS a m d) d ≐ monus a m := (congrAp2 remF e (.eqRefl _)).eqTrans q
  exact (Combinatorics.Bell.monus_monus hm).eqSymm.eqTrans (congrMonus (.eqRefl _) r.eqSymm)

/-- `lem:reduced` (injectivity): two reduced states with the same successor are equal. -/
theorem step_injective {m₁ d₁ m₂ d₂ : PTm n} (hA : Γ ⊢[PRAAx] lt (a * a) D) (hB : Γ ⊢[PRAAx] lt D (succ a * succ a))
    (h₁ : Γ ⊢[PRAAx] Red D a m₁ d₁) (h₂ : Γ ⊢[PRAAx] Red D a m₂ d₂)
    (em : Γ ⊢[PRAAx] mS a m₁ d₁ ≐ mS a m₂ d₂) (ed : Γ ⊢[PRAAx] dS D a m₁ d₁ ≐ dS D a m₂ d₂) :
    Γ ⊢[PRAAx] (m₁ ≐ m₂) ⋏ (d₁ ≐ d₂) := by
  have c₁ := step_closure hA hB h₁; have c₂ := step_closure hA hB h₂
  have hd' := pos_of_le_one (Prf.andE₁ (Prf.andE₂ (Prf.andE₁ c₁)))
  have hd : Γ ⊢[PRAAx] d₁ ≐ d₂ := by
    refine Combinatorics.BinomialIdentities.mul_cancel hd' ?_
    ipra_lc natEq (Prf.andE₂ (Prf.andE₂ c₂)) - natEq (Prf.andE₂ (Prf.andE₂ c₁)) -
      (𝔞 (mS a m₁ d₁) + 𝔞 (mS a m₂ d₂)) * natEq em - 𝔞 d₂ * natEq ed
  refine .andI ?_ hd
  exact (pred_recover hA hB h₁).eqTrans ((congrMonus (.eqRefl _) (congrAp2 remF (congrAdd (.eqRefl _) em) hd)).eqTrans
    (pred_recover hA hB h₂).eqSymm)

end Closure

end LeanProofs.IPRA.DiophantineNumberTheory.PellCFStep
