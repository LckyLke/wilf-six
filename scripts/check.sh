#!/usr/bin/env bash
# Build the proof and audit its dependencies. Challenge is a separate statement.
set -euo pipefail
cd "$(dirname "$0")/.."
sources=(Wilf.lean Wilf)
if [[ -f Solution.lean ]]; then sources+=(Solution.lean); fi
if grep -rnE '\b(sorry|admit|sorryAx|axiom|native_decide|implemented_by|ofReduceBool|ofReduceNat)\b' --include='*.lean' "${sources[@]}"; then
  echo "Unexpected proof shortcut found" >&2
  exit 1
else
  [[ $? == 1 ]] || exit 1
fi

lake build
theorems=(
  Wilf.NumSgp.wilf_five_bound
  Wilf.NumSgp.wilf_five
  Wilf.NumSgp.wilf_five_strict
  Wilf.NumSgp.wilf_le_five
  Wilf.wilf_five_plain
  Wilf.Six.rank_bound
  Wilf.Six.rank_subset_bound
  Wilf.Six.plane_bound
  Wilf.Six.face_count
  Wilf.Six.label_edge
  Wilf.Six.label_height
  Wilf.Six.label_missing
  Wilf.Six.position_eq
  Wilf.Six.old_eq
  Wilf.Six.height_bound
  Wilf.Six.fresh_eq
  Wilf.Six.rise
  Wilf.Six.transport
  Wilf.Six.arrival_new
  Wilf.Six.profile_cap
  Wilf.Six.heavy_terminal
  Wilf.Six.heavy_miss
  Wilf.Six.small_depth
  Wilf.Six.integer_local
  Wilf.Six.close_rows
  Wilf.Six.plain_of_coverage
  Wilf.Six.face_family
  Wilf.Six.in_domain
  Wilf.Six.InDomain.rename
  Wilf.Six.local_orbits
  Wilf.Six.Interval.sound
  Wilf.Six.plain_of_tables
  Wilf.Six.short_card
  Wilf.Six.short_large
  Wilf.Six.ShortCheck.exclude
  Wilf.Six.ShortCheck.row
  Wilf.Six.Sumset.count_eq
  Wilf.Six.Sumset.normalize
  Wilf.Six.Sumset.scan_sound
  Wilf.Six.short_check
  Wilf.Six.short_exclusion
  Wilf.Six.short_row
  Wilf.Six.long_word
  Wilf.Six.light_exists
  Wilf.Six.six_of_tables
  Wilf.Six.Entry.tests
  Wilf.Six.listed_ok
  Wilf.Six.six_of_assembly
  Wilf.Six.Orbits.walk_sound
  Wilf.Six.Orbits.transport_code
  Wilf.Six.orbit_coverage
  Wilf.Six.six_of_representatives
  Wilf.Six.Orbits.select
  Wilf.Six.Prices.representatives_ok
  Wilf.Six.six_of_prices
  Wilf.Six.Charge.balance_bound
  Wilf.Six.Charge.Term.total_bound
  Wilf.Six.Charge.rows
  Wilf.Six.Charge.Plan.rows
  Wilf.Six.Charge.six_of_local
  Wilf.Six.Charge.Choice.transport
  Wilf.Six.Charge.Frame.below
  Wilf.Six.Charge.linked_ok
  Wilf.Six.Charge.linked_of_listed
  Wilf.Six.Charge.six_of_comparisons
  Wilf.Six.Charge.delta_step
  Wilf.Six.Charge.fits_of_extremes
  Wilf.Six.Charge.Packet.rows_bound
  Wilf.Six.Charge.records_count
  Wilf.Six.Charge.headers
  Wilf.Six.Charge.six_of_pointwise
  Wilf.Six.Charge.Scan.admitted
  Wilf.Six.Charge.Scan.sweep_ok
  Wilf.Six.Charge.Scan.check_ok
  Wilf.Six.Charge.Scan.six_of_scan
  Wilf.Six.Charge.Scan.cached_eq
  Wilf.Six.Charge.Scan.run_eq
  Wilf.Six.Charge.Scan.six_of_run
  Wilf.Six.Charge.Scan.normal_all
  Wilf.Six.Charge.Scan.correction_zero
  Wilf.Six.Charge.Scan.packet_rows
  Wilf.Six.Charge.Lanes.nonnegative_ok
  Wilf.Six.Charge.Lanes.six_of_batches
  Wilf.Six.Charge.Lanes.balance_abs
  Wilf.Six.Charge.Lanes.small_all
  Wilf.Six.Charge.Lanes.delta_abs
  Wilf.Six.Charge.Lanes.margins_bounded
  Wilf.Six.Charge.Lanes.packed_ok
  Wilf.Six.Charge.Lanes.six_of_packed
  Wilf.Six.Charge.Scan.first_checked
  Wilf.Six.Charge.Scan.six_of_tail
  Wilf.NumSgp.conductor_six
  Wilf.Six.of_pairs
  Wilf.Six.three_low
  Wilf.Six.four_low
  Wilf.Six.of_three
  Wilf.Six.of_four
  Wilf.Six.of_full
  Wilf.NumSgp.wilf_six_small
  Wilf.NumSgp.wilf_six_bound
  Wilf.NumSgp.wilf_six_large
  Wilf.NumSgp.wilf_six_strict
  Wilf.wilf_six_plain_iff_remaining
  Wilf.wilf_six_plain_of_scan
  Wilf.wilf_six_range_plain
  Wilf.Six.Charge.Scan.tail_le
  Wilf.Six.Charge.Scan.stable_all
  Wilf.Six.Charge.Scan.six_of_short
  Wilf.Six.Charge.Grid.total_eq
  Wilf.Six.Charge.Grid.good_ok
  Wilf.Six.Charge.Grid.done_short
  Wilf.Six.Charge.Grid.of_complete
  Wilf.Six.Charge.Grid.all_scalar_of
  Wilf.Six.Charge.Grid.all_checked
  Wilf.Six.Charge.Grid.all_done
  Wilf.Six.Charge.Grid.scan_verified
  Wilf.Six.Charge.Grid.certified
  Wilf.Six.Charge.Scan.tail_checked
  Wilf.Six.Charge.Grid.page0
  Wilf.Six.Charge.Grid.page1
  Wilf.Six.Charge.Grid.page2
  Wilf.Six.Charge.Grid.page3
  Wilf.Six.Charge.Grid.page4
  Wilf.Six.Charge.Grid.page5
  Wilf.Six.Charge.Grid.page6
  Wilf.Six.Charge.Grid.page7
  Wilf.Six.Charge.Grid.page8
  Wilf.Six.Charge.Grid.page9
  Wilf.Six.Charge.Grid.page10
  Wilf.Six.Charge.Grid.page11
  Wilf.Six.Charge.Grid.page12
  Wilf.Six.Charge.Grid.page13
  Wilf.Six.Charge.Grid.page14
  Wilf.Six.Charge.Grid.page15
  Wilf.Six.Charge.Grid.page16
  Wilf.Six.Charge.Grid.page17
  Wilf.Six.Charge.Grid.page18
  Wilf.Six.Charge.Grid.page19
  Wilf.Six.Charge.Grid.page20
  Wilf.Six.Charge.Grid.page21
  Wilf.Six.Charge.Grid.page22
  Wilf.Six.Charge.Grid.page23
  Wilf.Six.Charge.Grid.page24
  Wilf.Six.Charge.Grid.page25
  Wilf.Six.Charge.Grid.page26
  Wilf.Six.Charge.Grid.page27
  Wilf.Six.Charge.Grid.page28
  Wilf.NumSgp.wilf_six
  Wilf.NumSgp.wilf_le_six
  Wilf.wilf_six_plain
)
{
  echo 'import Wilf'
  printf '#print axioms %s\n' "${theorems[@]}"
} > .lake/audit.lean
out="$(lake env lean .lake/audit.lean)" || { echo "$out" >&2; exit 1; }
echo "$out"
for thm in "${theorems[@]}"; do
  expected='[propext, Classical.choice, Quot.sound]'
  case "$thm" in
    Wilf.Six.Charge.records_count)
      grep -Fxq "'$thm' does not depend on any axioms" <<< "$out" ||
        { echo "Unexpected axioms for $thm" >&2; exit 1; }
      continue ;;
    Wilf.Six.listed_ok|Wilf.Six.Charge.Frame.below|Wilf.Six.Charge.linked_ok|\
    Wilf.Six.Charge.linked_of_listed|Wilf.Six.Charge.headers)
      expected='[propext, Quot.sound]' ;;
  esac
  grep -Fxq "'$thm' depends on axioms: $expected" <<< "$out" ||
    { echo "Unexpected axioms for $thm" >&2; exit 1; }
done
echo "All ${#theorems[@]} axiom checks passed."
