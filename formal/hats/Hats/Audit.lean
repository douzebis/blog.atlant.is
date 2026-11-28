-- SPDX-FileCopyrightText: 2026 Frederic Ruget <fred@atlant.is> (GitHub: @douzebis)
--
-- SPDX-License-Identifier: MIT

import Hats.Assoc
import Hats.Rates
import Hats.Crush
import Hats.Optimal
import Hats.Schemes
import Hats.Dual
import Hats.Equivalent
import Hats.Hints
import Hats.TwistedShift
import Hats.Substitute
import Hats.Instances
import Hats.Three
import Hats.ThreeSub
import Hats.ThreeLimit
import Hats.Players
import Hats.PlayersLimit
import Hats.Biased
import Hats.BiasedSub
import Hats.Five
import Hats.Up
import Hats.BestAnswer
import Hats.Loose
import Hats.Renamed
import Hats.SchemeRate
import Hats.CarterCut
import Hats.CarterRule
import Hats.TwistedNew
import Hats.Four4
import Hats.Three6
import Hats.Four
import Hats.Conjecture
import Hats.Topology
import Hats.Measurable
import Hats.Readers
import Hats.SearchRun
import Hats.SearchProgram

/-!
# What the proofs rest on

The check fails if a theorem listed here depends on anything besides
Lean's three standard axioms.
-/

open Hats

#print axioms hits_congr
#print axioms hits_lr
#print axioms hits_rr
#print axioms hits_dr
#print axioms hits_congr_white
#print axioms hits_congr_black
#print axioms hits_ls
#print axioms hits_rs
#print axioms hits_ds
#print axioms hits_const
#print axioms hits_lowBlack
#print axioms hits_lowWhite
#print axioms hits_carter
#print axioms hits_reyes
#print axioms hits_emb
#print axioms lr_assoc
#print axioms rr_assoc
#print axioms Equivalent.hits_eq
#print axioms equivalent_of_eq_off_white
#print axioms hits_const_outside
#print axioms hits_top
#print axioms lowBlack_spec
#print axioms lowBlack_zero
#print axioms lowWhite_spec
#print axioms lowWhite_ones
#print axioms rate_lr
#print axioms rate_rr
#print axioms rate_dr
#print axioms rate_ls
#print axioms rate_rs
#print axioms rate_ds
#print axioms rate_emb
#print axioms rate_lowBlack
#print axioms rate_lowWhite
#print axioms rate_carterOdd
#print axioms rate_carterEven
#print axioms rate_reyes
#print axioms tendsto_rate_lowBlack
#print axioms tendsto_rate_lowWhite
#print axioms tendsto_rate_carter
#print axioms tendsto_rate_reyes
#print axioms hits_swapStrat
#print axioms exists_crushed
#print axioms hits_one_le
#print axioms hits_two_le
#print axioms rateInf_lift
#print axioms abs_rateInf_sub_rate_le
#print axioms limitOf_eq
#print axioms rateInf_limitOf
#print axioms lowBlackInf_spec
#print axioms rateInf_lowBlackInf
#print axioms rateInf_carterInf
#print axioms reyesInf_spec
#print axioms rateInf_reyesInf
#print axioms mk_stack
#print axioms continuum_lt_mk_strategies
#print axioms tendsto_trunc
#print axioms continuous_lift
#print axioms carterOdd_zero
#print axioms carterOdd_ones
#print axioms measurable_limitOf
#print axioms measurableSet_hitSet
#print axioms measurableSet_hitSet_lowBlackInf
#print axioms measurableSet_hitSet_carterInf
#print axioms measurableSet_hitSet_reyesInf
#print axioms lowBlackReader_outputs
#print axioms carterReader_outputs
#print axioms reyesReader_outputs
#print axioms lowBlackReader_computable
#print axioms carterReader_computable
#print axioms reyesReader_computable
#print axioms hits_le_best
#print axioms exists_hits_eq_best
#print axioms bestFast_eq_best
#print axioms best_three
#print axioms hits_three_le
#print axioms go_toNat
#print axioms search_toNat
#print axioms search_spec
#print axioms schemeScore_empty
#print axioms schemeScore_le
#print axioms schemeScore_le_seven_twentieths
#print axioms hits_dual
#print axioms hits_sibling
#print axioms sibling_eq
#print axioms lr_swap_low
#print axioms lr_swap_high
#print axioms rr_swap_low
#print axioms rr_swap_high
#print axioms dr_swap_low
#print axioms dr_swap_high
#print axioms ls_swap
#print axioms rs_swap
#print axioms ds_swap
#print axioms sibling_eq_swap
#print axioms hat_stackOf_le
#print axioms sum_stackOf
#print axioms hitsTwo_le_hintWins
#print axioms hitsTwo_le_of_hint_le
#print axioms hitsTwo_four_le
#print axioms hitsTwo_five_le
#print axioms hits_tds
#print axioms tds_proper
#print axioms hits_sub
#print axioms sub_proper
#print axioms tds_eq_sub
#print axioms hits_tds_of_sub
#print axioms ls_eq_sub
#print axioms rs_eq_sub
#print axioms ds_eq_sub
#print axioms lr_eq_sub
#print axioms rr_eq_sub
#print axioms dr_eq_sub
#print axioms hits_ds_of_sub
#print axioms wins3_reset
#print axioms wins3_sub
#print axioms tendsto_rate3
#print axioms winsN_reset
#print axioms resetCard_add
#print axioms tendsto_rateN
#print axioms limitN_eq
#print axioms val_lr
#print axioms val_c3
#print axioms tendsto_whiteChain
#print axioms val_whiteChain
#print axioms val_dual
#print axioms val_sub
#print axioms carterOdd_words
#print axioms carter_words
#print axioms carterEven_words
#print axioms carter_cut
#print axioms hits_sr
#print axioms tendsto_rate_schemeChain
#print axioms hits_renamed
#print axioms dr_renamed_high
#print axioms rr_eq_dual_lr
#print axioms hits_dr_nestings
#print axioms tendsto_rate_drChain_carterEven
#print axioms tds_not_renamed_ds
#print axioms conjecture_iff
#print axioms hits_sub_le
#print axioms tendsto_rate_drChain_carterOdd
#print axioms tendsto_four3
#print axioms tendsto_four4
#print axioms tendsto_five3
#print axioms upN_proper
#print axioms upN_blind
#print axioms winsS_up
#print axioms tendsto_rateS
#print axioms ds_step
#print axioms rs_step
#print axioms carter_best_answer
#print axioms tendsto_six
