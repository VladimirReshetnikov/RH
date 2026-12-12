import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.DivUnique
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.PrimeReading

/-!
# GRH in iPRA, step 34: the packet's `divides` and `irred` as word statements

The packet's polynomial tests compare monic polynomials `(e, a)` (degree `e`, lower word `a`)
coefficient by coefficient. With the full words `D + p^e` of `GRH/Arithmetic/Polynomials/PolyMonomial` they become word
statements in the ring of `GRH/Arithmetic/Polynomials/PolyOps`:

* `SumAlgebra.agg_eq_sum`: a packet sum (`aggAt .total`) equals a library sum (`sumF`) with the same terms;
* `convTm_eq`: the packet's convolution of two monic polynomials is the library convolution
  `conv` of their full words;
* `divides_of_word` (E1): a factorization `(e, a) · (d − e, b) = (d, w)` of full words gives
  `divides(p, e, a, d, w) = 1`; `word_of_divides` is the converse with the packet's quotient word;
* `irred_no_div` (E2): `irred(p, e, a) ≥ 1` gives `divides(p, t + 1, b, e, a) = 0` for every
  monic candidate of degree `1 ≤ t + 1 < e`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num)
open LeanProofs.ConciseIPRA.Syn (var)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append_bound)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## From packet sums to library sums -/

theorem shift_cases {m : Nat} (j : PTm k) (e : Fin m → PTm k) :
    (fun l : Fin (m + 1) => Syn.shift (Fin.cases (motive := fun _ => PTm k) j e l)) =
      Fin.cases (motive := fun _ => PTm (k + 1)) (Syn.shift j) (fun l => Syn.shift (e l)) := by
  funext l; refine Fin.cases ?_ (fun _ => ?_) l <;> rfl

theorem shf_app {m : Nat} (f : PR m) (v : Fin m → PTm k) :
    Syn.shift (app f v) = app f (fun l => Syn.shift (v l)) := by
  show Syn.subst _ (app f v) = _; rw [ConciseIPRA.PTm.subst_app]; rfl

/-- The packet's convolution of `(e, a)` and `(h, b)` is the convolution of their full words. -/
theorem convTm_eq (e6 : Fin 6 → PTm k) (hp2 : Γ ⊢[PRAAx] le (num 2) (e6 0))
    (ha : Γ ⊢[PRAAx] lt (e6 2) (pw (e6 0) (e6 1))) (hb : Γ ⊢[PRAAx] lt (e6 4) (pw (e6 0) (e6 3))) (j : PTm k) :
    Γ ⊢[PRAAx] convTm j e6 ≐ conv (e6 0) (fullWord (e6 0) (e6 1) (e6 2)) (fullWord (e6 0) (e6 3) (e6 4)) j := by
  refine (agg_eq_sum convBody convB (Fin.cases j e6)
    (pack4 (e6 0) (fullWord (e6 0) (e6 1) (e6 2)) (fullWord (e6 0) (e6 3) (e6 4)) j) (j + num 1) ?_).eqTrans
      (congrAp2 (sumF convB) ((add_succ j zero).eqTrans (congrSucc (add_zero j))) (.eqRefl _))
  rw [show bodyAt convBody (var 0) (fun l => Syn.shift (Fin.cases j e6 l)) =
    bodyAt convBody (var 0) (Fin.cases (Syn.shift j) (fun l => Syn.shift (e6 l))) from
    congrArg (bodyAt convBody (var 0)) (shift_cases j e6)]
  simp only [pack4, shift_pairT, shf_fullWord]
  exact (readConv _ _ _).eqTrans ((congrMul (full_coef (shift_two_le hp2).wk (shift_lt_pw ha).wk _).eqSymm
    (full_coef (shift_two_le hp2).wk (shift_lt_pw hb).wk _).eqSymm).eqTrans (conv_term _ _ _ _ _).eqSymm)

/-! ## `divides` -/

/-- `x = y` gives `y + 1 = x + 1` with the packet's numeral `1`. -/
theorem succ_eq_add_one' {x y : PTm k} (h : Γ ⊢[PRAAx] x ≐ y) : Γ ⊢[PRAAx] succ y ≐ x + num 1 :=
  ((congrSucc h.eqSymm).eqTrans (congrSucc (add_zero _).eqSymm)).eqTrans (add_succ _ _).eqSymm

/-- Coefficient `j < N` of a product equation of full words, as the packet's product test reads it. -/
theorem pe_coef (e6 : Fin 6 → PTm k) {N d j : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) (e6 0))
    (ha : Γ ⊢[PRAAx] lt (e6 2) (pw (e6 0) (e6 1))) (hb : Γ ⊢[PRAAx] lt (e6 4) (pw (e6 0) (e6 3)))
    (hw : Γ ⊢[PRAAx] lt (e6 5) (pw (e6 0) d)) (hd : Γ ⊢[PRAAx] e6 1 + e6 3 ≐ d) (hj : Γ ⊢[PRAAx] lt j N)
    (hprod : Γ ⊢[PRAAx] pmul (e6 0) N (fullWord (e6 0) (e6 1) (e6 2)) (fullWord (e6 0) (e6 3) (e6 4)) ≐
      fullWord (e6 0) d (e6 5)) :
    Γ ⊢[PRAAx] pmod (convTm j e6) (e6 0) ≐ app PacketPolynomial.monicAt (four (e6 0) (e6 1 + e6 3) (e6 5) j) :=
  let hp := le_trans le_one_two hp2
  (pmod_eq_rem _ _ hp).eqTrans ((congrAp2 remF (convTm_eq e6 hp2 ha hb j) (.eqRefl _)).eqTrans
    ((pmul_coef _ _ _ _ hp hj).eqSymm.eqTrans ((coef_congr (.eqRefl _) hprod (.eqRefl _)).eqTrans
      ((full_coef hp2 hw j).eqTrans (four_congr _ (.eqRefl _) hd.eqSymm (.eqRefl _) (.eqRefl _))))))

/-- E1: a factorization of full words gives `divides = 1`. -/
theorem divides_of_word {p e a d w b N : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (ha : Γ ⊢[PRAAx] lt a (pw p e)) (hb : Γ ⊢[PRAAx] lt b (pw p (monus d e))) (hw : Γ ⊢[PRAAx] lt w (pw p d))
    (hed : Γ ⊢[PRAAx] le e d) (hdN : Γ ⊢[PRAAx] lt d N)
    (hprod : Γ ⊢[PRAAx] pmul p N (fullWord p e a) (fullWord p (monus d e) b) ≐ fullWord p d w) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a d w) ≐ succ zero := by
  refine div_intro (five p e a d w) hed hb (pe_intro _ ?_)
  have hd : Γ ⊢[PRAAx] e + monus d e ≐ d := (eq_add_of_le hed).eqSymm
  have hds := Order.shift_eq hd; rw [shf_add] at hds
  have hprods := Order.shift_eq hprod; simp only [pmul, shift_four, shf_fullWord] at hprods
  exact pe_coef (fun l => Syn.shift (six p e a (monus d e) b w l)) (shift_two_le hp2).wk (shift_lt_pw ha).wk
    (shift_lt_pw hb).wk (shift_lt_pw hw).wk hds.wk
    (lt_of_lt_of_le Prf.hyp0 (Order.shift_le (le_congr (succ_eq_add_one' hd) (.eqRefl _) hdN)).wk) hprods.wk

/-- The converse of E1: `divides = 1` gives the packet's quotient word and the factorization of full
words (of length `d + 1`). -/
theorem word_of_divides {p e a d w : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (ha : Γ ⊢[PRAAx] lt a (pw p e)) (hw : Γ ⊢[PRAAx] lt w (pw p d))
    (hdiv : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a d w) ≐ succ zero) :
    Γ ⊢[PRAAx] le e d ⋏ (lt (quotWord (five p e a d w)) (pw p (monus d e)) ⋏
      (pmul p (succ d) (fullWord p e a) (fullWord p (monus d e) (quotWord (five p e a d w))) ≐
        fullWord p d w)) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hel := div_elim (five p e a d w) hdiv
  have hq := hel.andE₂.andE₁
  refine .andI hel.andE₁ (.andI hq (word_ext hp (pmul_lt _ _ _ _ hp) (append_bound p d w (succ zero) hw hp2) ?_))
  have hds := Order.shift_eq (eq_add_of_le hel.andE₁).eqSymm; rw [shf_add] at hds
  have hpes := Order.shift_eq
    (le_antisymm (le_congr (readProductEquals _).eqSymm (.eqRefl _) (every_le_one _ _ _)) hel.andE₂.andE₂)
  rw [shf_app, shift_succ'', shf_zero] at hpes
  simp only [pmul, shift_four, shf_fullWord, shift_succ'']
  have hps : (lt (var 0) (succ (Syn.shift d)) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  exact (pmul_coef _ _ _ _ hps Prf.hyp0).eqTrans
    ((congrAp2 remF (convTm_eq (fun l => Syn.shift (six p e a (monus d e) (quotWord (five p e a d w)) w l))
      (shift_two_le hp2).wk (shift_lt_pw ha).wk (shift_lt_pw hq).wk (var 0)).eqSymm (.eqRefl _)).eqTrans
      ((pmod_eq_rem _ _ hps).eqSymm.eqTrans
        ((pe_elim (fun l => Syn.shift (six p e a (monus d e) (quotWord (five p e a d w)) w l))
          hpes.wk (lt_congr (.eqRefl _) (succ_eq_add_one' hds.wk) Prf.hyp0)).eqTrans
          ((four_congr _ (.eqRefl _) hds.wk (.eqRefl _) (.eqRefl _)).eqTrans
            (full_coef (shift_two_le hp2).wk (shift_lt_pw hw).wk _).eqSymm))))

/-! ## `irred` -/

abbrev irrInner : E ["b", "t", "p", "e", "a"] :=
  eqB (call PacketPolynomial.divides [v "p", v "t" + 1, v "b", v "e", v "a"]) 0

abbrev irrOuter : E ["t", "p", "e", "a"] := allTo "b" (powE (v "p") (v "t" + 1)) irrInner

theorem readIrred (w3 : Fin 3 → PTm k) :
    Γ ⊢[PRAAx] app PacketPolynomial.irred w3 ≐
      leBit (num 1) (w3 1) * aggAt .everyBit irrOuter (monus (w3 1) (num 1)) w3 :=
  readMul (readLeB (readNum _ _) (readVar _ _)) (readAgg .everyBit "t" irrOuter (readSub (readVar _ _) (readNum _ _)))

theorem readIrrOuter (t : PTm k) (w3 : Fin 3 → PTm k) :
    Γ ⊢[PRAAx] bodyAt irrOuter t w3 ≐ aggAt .everyBit irrInner (pw (w3 0) (t + num 1)) (Fin.cases t w3) :=
  readAgg .everyBit "b" irrInner (readPow (readVar _ _) (readAdd (readVar _ _) (readNum _ _)))

theorem readIrrInner (b t : PTm k) (w3 : Fin 3 → PTm k) :
    Γ ⊢[PRAAx] bodyAt irrInner b (Fin.cases t w3) ≐
      zbit (app PacketPolynomial.divides (five (w3 0) (t + num 1) b (w3 1) (w3 2))) :=
  readEqB (readCall5 _ (readVar _ _) (readAdd (readVar _ _) (readNum _ _)) (readVar _ _) (readVar _ _)
    (readVar _ _)) (readNum _ _)

/-- E2: an irreducible `(e, a)` has no monic divisor of degree `1 ≤ t + 1 < e`. -/
theorem irred_no_div {p e a t b : PTm k}
    (hirr : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p e a)))
    (ht : Γ ⊢[PRAAx] lt t (monus e (num 1))) (hb : Γ ⊢[PRAAx] lt b (pw p (t + num 1))) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p (t + num 1) b e a) ≐ num 0 :=
  let hO := le_antisymm (every_le_one _ _ _) (one_le_right (le_congr (.eqRefl _) (readIrred (three p e a)) hirr))
  let hI := le_antisymm (every_le_one _ _ _) (le_congr (.eqRefl _) (readIrrOuter t _) (all_elim irrOuter (three p e a) hO ht))
  eq_of_eqBit (le_congr (.eqRefl _) (readIrrInner b t _) (all_elim irrInner (Fin.cases t (three p e a)) hI hb))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
