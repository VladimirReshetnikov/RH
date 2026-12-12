import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.InverseSearch

/-!
# GRH in iPRA, step 39: passing a later label through a removed factor

Step (d) of the plan for `factorWordBound` scans the accepted irreducible labels and divides
each one out of a residual `R`. Its local step is the transfer of the report (formal chapter,
`frm:budget-peel`): if two distinct accepted irreducible labels `G = (g, b)` and `L = (e, a)`
both divide the residual `R = (r, Dr)`, then `L` divides the quotient `R / G`, read with the
packet's own quotient word (`divides_transfer`). With the Bézout rows `U · G + V · L = 1` of
step (c) (`GRH/Arithmetic/Residue/InverseSearch.bezout_rows`) and `R = G · Q = L · W`,

    Q = (U · G + V · L) · Q = U · L · W + V · L · Q = L · (U · W + V · Q).

The cofactor `T = U · W + V · Q` is monic of degree `deg Q − e` (`GRH/Arithmetic/Residue/InverseStep.cofactor_full`),
so the packet's divisor bit for `L` on `Q` is `1` (`GRH/Arithmetic/Residue/PacketDivides.divides_of_word`).

The supporting facts:
* `conv_full_high`, `pmul_full_low`: a product of monic words of degrees `g` and `h` has no
  coefficient above `g + h`;
* `pmul_shrink`: a product below `p^M` is the same word at the widths `N ≥ M` and `M` (this moves
  the packet's factorizations, read at width `r + 1`, to a common width);
* `GRH/Arithmetic/Residue/InverseStep.deg_le_of_mul` bounds the divisor degree by the product degree;
* `bezV_lt`: the second Bézout row is below `p^{g+1}`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Products of monic words -/

theorem succ_width_sum (g h : PTm k) :
    Γ ⊢[PRAAx] succ g + succ h ≐ succ (succ (g + h)) :=
  (succ_add _ _).eqTrans (congrSucc (add_succ _ _))

/-- The convolution of monic words of degrees `g` and `h` vanishes above `g + h`. -/
theorem conv_full_high {p g A h B j : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hA : Γ ⊢[PRAAx] lt A (pw p g)) (hB : Γ ⊢[PRAAx] lt B (pw p h)) (hj : Γ ⊢[PRAAx] lt (g + h) j) :
    Γ ⊢[PRAAx] conv p (fullWord p g A) (fullWord p h B) j ≐ zero :=
  conv_high_zero_of_le_succ (le_trans le_one_two hp2) (full_lt hp2 hA) (full_lt hp2 hB)
    (le_congr (succ_width_sum g h).eqSymm (.eqRefl _) (Order.succ_le_succ hj))

/-- A product of monic words of degrees `g`, `h` with `g + h ≤ d < N` is below `p^{d+1}`. -/
theorem pmul_full_low {p N g A h B d : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hA : Γ ⊢[PRAAx] lt A (pw p g)) (hB : Γ ⊢[PRAAx] lt B (pw p h)) (hd : Γ ⊢[PRAAx] le (g + h) d)
    (hdN : Γ ⊢[PRAAx] lt d N) :
    Γ ⊢[PRAAx] lt (pmul p N (fullWord p g A) (fullWord p h B)) (pw p (succ d)) :=
  pmul_low_of_le_succ (le_trans le_one_two hp2) (full_lt hp2 hA) (full_lt hp2 hB)
    (le_congr (succ_width_sum g h).eqSymm (.eqRefl _) (Order.succ_le_succ (Order.succ_le_succ hd))) hdN

/-- A product below `p^M`, `M ≤ N`, is the same word at the widths `N` and `M`. -/
theorem pmul_shrink {p N M a b : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hMN : Γ ⊢[PRAAx] le M N)
    (hX : Γ ⊢[PRAAx] lt (pmul p N a b) (pw p M)) : Γ ⊢[PRAAx] pmul p N a b ≐ pmul p M a b := by
  refine word_ext hp hX (pmul_lt _ _ _ _ hp) ?_
  simp only [pmul, shift_four]
  have hps : (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  exact (pmul_coef _ _ _ _ hps (lt_of_lt_of_le Prf.hyp0 (Order.shift_le hMN).wk)).eqTrans
    (pmul_coef _ _ _ _ hps Prf.hyp0).eqSymm

/-- Read the packet's quotient and monic factorization at any width above the dividend degree. -/
theorem word_of_divides_at_width {p N e a d w : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (ha : Γ ⊢[PRAAx] lt a (pw p e)) (hw : Γ ⊢[PRAAx] lt w (pw p d))
    (hdN : Γ ⊢[PRAAx] lt d N)
    (hdiv : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a d w) ≐ succ zero) :
    Γ ⊢[PRAAx] le e d ⋏ (lt (quotWord (five p e a d w)) (pw p (monus d e)) ⋏
      (pmul p N (fullWord p e a) (fullWord p (monus d e) (quotWord (five p e a d w))) ≐
        fullWord p d w)) := by
  have facts := word_of_divides hp2 ha hw hdiv
  exact .andI facts.andE₁ (.andI facts.andE₂.andE₁
    ((pmul_shrink (le_trans le_one_two hp2) hdN
      (pmul_full_low hp2 ha facts.andE₂.andE₁ (le_congr (eq_add_of_le facts.andE₁) (.eqRefl d) (le_refl d)) hdN)).eqTrans
      facts.andE₂.andE₂))

/-! ## The size of the second Bézout row -/

theorem bezV_lt {p N e Dh g Dg : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hDh : Γ ⊢[PRAAx] lt Dh (pw p e))
    (hDg : Γ ⊢[PRAAx] lt Dg (pw p g)) (hU : Γ ⊢[PRAAx] lt (bezU p N e Dh g Dg) (pw p e))
    (hN : Γ ⊢[PRAAx] le (e + succ g) N) :
    Γ ⊢[PRAAx] lt (bezV p N e Dh g Dg) (pw p (succ g)) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  exact pneg_low hp (qmod_small hp2 hDh (le_trans (le_add_right e (succ g)) hN) hN
    (pmul_low hp hU (full_lt hp2 hDg) hN)) (le_trans (le_add_left (succ g) e) hN)

/-! ## The transfer -/

/-- Distinct accepted irreducible labels `G = (g, b)` and `L = (e, a)` dividing `R = (r, Dr)` at a
prime `p`: then `L` divides the packet's quotient `R / G`. Any `N ≥ 3(r + 1)` serves as the
working width. -/
theorem divides_transfer {p N e a g b r Dr : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (ha : Γ ⊢[PRAAx] lt a (pw p e)) (hb : Γ ⊢[PRAAx] lt b (pw p g)) (hDr : Γ ⊢[PRAAx] lt Dr (pw p r))
    (he1 : Γ ⊢[PRAAx] le (succ zero) e)
    (hirrL : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p e a)))
    (hirrG : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p g b)))
    (hdist : Γ ⊢[PRAAx] neg ((e ≐ g) ⋏ (a ≐ b)))
    (hdivG : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p g b r Dr) ≐ succ zero)
    (hdivL : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a r Dr) ≐ succ zero)
    (hN : Γ ⊢[PRAAx] le (succ r + succ r + succ r) N) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a (monus r g) (quotWord (five p g b r Dr))) ≐
      succ zero := by
  let L := fullWord p e a; let G := fullWord p g b
  let Q := fullWord p (monus r g) (quotWord (five p g b r Dr))
  let W := fullWord p (monus r e) (quotWord (five p e a r Dr))
  let U := bezU p N e a g b; let V := bezV p N e a g b
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hSS := le_trans (le_add_right (succ r + succ r) (succ r)) hN
  have hSN : Γ ⊢[PRAAx] lt r N := le_trans (le_add_right (succ r) (succ r)) hSS
  have wG := word_of_divides_at_width hp2 hb hDr hSN hdivG
  have wL := word_of_divides_at_width hp2 ha hDr hSN hdivL
  have heS := le_trans wL.andE₁ (le_succ_self r); have hgS := Order.succ_le_succ wG.andE₁
  have hQ := wG.andE₂.andE₁
  have hwN := le_trans (add_le_add_left (succ r + succ r) heS) hN
  have hdN := lt_of_le_of_lt (Common.monus_le_self r g) hSN
  have hQS := full_lt_width hp2 hQ (Order.succ_le_succ (Common.monus_le_self r g))
  have hWS := full_lt_width hp2 wL.andE₂.andE₁ (Order.succ_le_succ (Common.monus_le_self r e))
  obtain ⟨hB, hU⟩ := bezout_rows hp2 hpc ha hb
    (le_trans (Common.add_le_add (Common.add_le_add heS (Order.succ_le_succ wL.andE₁)) hgS) hN) he1 hirrL hirrG hdist
  have hLT : Γ ⊢[PRAAx] pmul p N L (padd p N (pmul p N U W) (pmul p N V Q)) ≐ Q :=
    (((pmul_one_left p N _ hp2 (lt_of_lt_of_le hQS (pw_le_pw_exp hp hSN))).eqSymm.eqTrans
      ((four_congr mulProg (.eqRefl p) (.eqRefl N) hB.eqSymm (.eqRefl Q)).eqTrans
        ((pmul_add_left p N hp (pmul p N U G) (pmul p N V L) Q).eqTrans
          ((four_congr addProg (.eqRefl _) (.eqRefl _)
            ((pmul_assoc _ _ _ _ _ hp).eqTrans
              ((four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (wG.andE₂.andE₂.eqTrans wL.andE₂.andE₂.eqSymm)).eqTrans
                ((pmul_assoc _ _ _ _ _ hp).eqSymm.eqTrans
                  ((four_congr mulProg (.eqRefl _) (.eqRefl _) (pmul_comm _ _ _ _ hp) (.eqRefl _)).eqTrans
                    (pmul_assoc _ _ _ _ _ hp)))))
            ((four_congr mulProg (.eqRefl _) (.eqRefl _) (pmul_comm _ _ _ _ hp) (.eqRefl _)).eqTrans
              (pmul_assoc _ _ _ _ _ hp))).eqTrans
            (pmul_add_right p N L (pmul p N U W) (pmul p N V Q) hp).eqSymm))))).eqSymm
  have hT : Γ ⊢[PRAAx] lt (padd p N (pmul p N U W) (pmul p N V Q)) (pw p (succ r + succ r)) :=
    padd_low hp (pmul_low hp (lt_of_lt_of_le hU (pw_le_pw_exp hp heS)) hWS hSS)
      (pmul_low hp (lt_of_lt_of_le (bezV_lt hp2 ha hb hU (le_trans (Common.add_le_add heS hgS) hSS))
        (pw_le_pw_exp hp hgS)) hQS hSS) hSS
  have hTL := (pmul_comm _ _ _ _ hp).eqTrans hLT
  have hed := deg_le_of_mul hp2 ha hT hwN hQ hTL
  have hTfull := cofactor_full hp2 ha hQ hed hdN hT hwN
    (le_trans (Order.succ_le_succ (le_trans (Common.monus_le_self _ _) (Common.monus_le_self r g)))
      (le_add_right (succ r) (succ r))) hTL
  exact divides_of_word hp2 ha (rem_pw_lt hp) hQ hed hdN
    ((four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) hTfull.eqSymm).eqTrans hLT)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
