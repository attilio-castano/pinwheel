"""Pin suites with a simultaneous Lean stimulus and optional partition replay.

The same suite functions take None for source-only execution. Every suite
also runs a problem-specific oracle including the designated wrong results.
"""
from hashlib import sha256

from streaming_wire_cases import require

from . import (address_pins, admission_pins, alignment_pins, allocation_pins, arbitration_pins,
               barrier_pins, booking_panel, booking_pins, cadence_pins, catalan_pins,
               checkpoint_pins, compatibility_pins, context_pins, count_pins, coverage_pins, crossings,
               deadline_pins, dial_trials, duplex_pins,
               final_pins, flow_date_demos, flow_example_pins, flow_pins, front_pins, hall_pins,
               handoff_pins, matrix_pins, opportunity_pins, option_pins,
               overlap_pins, ownership_pins, priority_pins, quiet_trials, rank_pins, relation_pins,
               rectangle_pins, relative_pins, revival_pins, ring_pins, rule_pins, run_pins, serial_alignment_pins,
               skew_pins, stages_pins, standing_pins, statistic_pins, switch_pins, tally_pins,
               team_pins,
               timed_pins, triangle_pins, turn_pins, veto_pins, vote_pins, weighted_pins,
               window_pins)

SHORT = (
    rank_pins.rank, rank_pins.rank_controls,
    rule_pins.rules, rule_pins.rule_controls,
    compatibility_pins.compatibility, compatibility_pins.compatibility_controls,
    compatibility_pins.compatibility_skew,
    final_pins.final_veto, final_pins.final_control,
    window_pins.windows, window_pins.window_controls,
    vote_pins.votes, vote_pins.vote_controls,
    count_pins.counts, count_pins.count_controls,
    barrier_pins.barriers, barrier_pins.barrier_controls,
    triangle_pins.triangles, matrix_pins.matrix,
    ownership_pins.ownership, ring_pins.ring,
    run_pins.runs, run_pins.run_controls,
    relative_pins.relative, relative_pins.relative_controls,
)
LARGE = (
    rank_pins.rank_large, rule_pins.rules_large, compatibility_pins.compatibility_large,
    final_pins.crossover, window_pins.staggered_crossover, vote_pins.vote_large,
    count_pins.count_large, triangle_pins.triangle_large, ownership_pins.ownership_large,
    ring_pins.ring_large, run_pins.run_large, relative_pins.relative_large,
)
# Select these explicitly with --suite to preserve the two baseline groups.
TIMESTAMPS = (
    weighted_pins.calendars, weighted_pins.calendar_controls, weighted_pins.aliases,
    coverage_pins.coverage, coverage_pins.coverage_controls,
)
BOOKING = (
    booking_pins.bookings, booking_pins.booking_controls,
    booking_panel.booking_panel, booking_panel.timed_holds,
)
CATALAN = (catalan_pins.rules_series, catalan_pins.itineraries)
FRONTS = (front_pins.masked, front_pins.deadlines)
ALIGNMENTS = (alignment_pins.alignments, alignment_pins.alignment_controls, alignment_pins.alignment_long,
              serial_alignment_pins.serial_lcs, serial_alignment_pins.serial_long)
VETO = (veto_pins.positions, veto_pins.position_controls, veto_pins.pulses)
RELATIONS = (relation_pins.paths, relation_pins.path_controls, crossings.crossings, crossings.crossing_large)
TURNS = (turn_pins.turnaround, turn_pins.turn_controls, turn_pins.turn_margin, turn_pins.turn_large)
CONTEXTS = (context_pins.context_boot, context_pins.context_controls, context_pins.closures,
            context_pins.disjunctions, context_pins.one_hop)
OPTIONS = (option_pins.option_start, option_pins.option_controls,
           option_pins.option_sweep, option_pins.option_plans)
SKEW = (skew_pins.skew_controls, skew_pins.skew_small, skew_pins.skew_plans, skew_pins.skew_large)
STATISTICS = (statistic_pins.stat_controls, statistic_pins.stat_small, statistic_pins.stat_plans,
              statistic_pins.stat_large)
ALLOCATION = (allocation_pins.alloc_controls, allocation_pins.alloc_small, allocation_pins.alloc_chain,
              allocation_pins.alloc_panel)
HALL = (hall_pins.hall_controls, hall_pins.hall_small, hall_pins.hall_chain, hall_pins.hall_panel)
TIMED = (timed_pins.timed_margin, timed_pins.timed_small, timed_pins.timed_plans, timed_pins.timed_scale)
TEAM = (team_pins.team_controls, team_pins.team_small, team_pins.team_plans, team_pins.team_scale)
ADDRESS = (address_pins.address_controls, address_pins.address_private,
           address_pins.address_rules, address_pins.address_scale)
OVERLAP = (overlap_pins.overlap_small, overlap_pins.overlap_controls,
           overlap_pins.overlap_panel, overlap_pins.overlap_scale)
TALLY = (tally_pins.tally_small, tally_pins.tally_controls, tally_pins.tally_panel,
         tally_pins.tally_scale, tally_pins.tally_baseline)
STAGES = (stages_pins.stages_small, stages_pins.stages_controls, stages_pins.stages_panel,
          stages_pins.stages_scale)
CADENCE = (
    cadence_pins.cadence_controls, cadence_pins.cadence_maxima, cadence_pins.cadence_joint,
    cadence_pins.cadence_scale,
)
ARBITRATION = (
    arbitration_pins.arbitration_small, arbitration_pins.arbitration_controls,
    arbitration_pins.arbitration_flags, arbitration_pins.arbitration_pilot,
    arbitration_pins.arbitration_panel,
)
ADMISSIONS = (
    admission_pins.admissions_small, admission_pins.admissions_controls,
    admission_pins.admissions_pilot, admission_pins.admissions_panel,
)
REVIVAL = (
    revival_pins.revival_cycle, revival_pins.revival_control, revival_pins.revival_enable,
    revival_pins.revival_series,
)
HANDOFF = (
    handoff_pins.handoff_small, handoff_pins.handoff_faults, handoff_pins.handoff_row,
    handoff_pins.handoff_panel,
)
SWITCH = (
    switch_pins.switch_small, switch_pins.switch_controls, switch_pins.switch_teams,
    switch_pins.switch_byte,
)
PRIORITY = (
    priority_pins.priority_small, priority_pins.priority_control, priority_pins.priority_edit,
    priority_pins.priority_compare,
)
DUPLEX = (
    duplex_pins.duplex_small, duplex_pins.duplex_controls, duplex_pins.duplex_witness,
    duplex_pins.duplex_path, duplex_pins.duplex_orders,
)
DEADLINES = (
    deadline_pins.deadlines_small, deadline_pins.deadlines_direct, deadline_pins.deadlines_dense,
    deadline_pins.deadlines_count,
)
STANDING = (
    standing_pins.standing_small, standing_pins.standing_trio, standing_pins.standing_controls,
    standing_pins.standing_rank, standing_pins.standing_market,
)
PANEL = (
    checkpoint_pins.checkpoint_ranks, checkpoint_pins.checkpoint_dispatch,
    rectangle_pins.rectangle_small, rectangle_pins.rectangle_costs,
    rectangle_pins.rectangle_gain, rectangle_pins.rectangle_zero,
)
OPPORTUNITY = (
    opportunity_pins.opportunity_small, opportunity_pins.opportunity_controls,
    opportunity_pins.opportunity_fleet,
)
FLOW = (flow_pins.flow_drain, flow_pins.flow_repair, flow_pins.flow_controls,
        flow_pins.flow_chain, flow_pins.flow_tables)
INTERACTIONS = (flow_example_pins.timing_cells, flow_example_pins.appointments,
                flow_example_pins.appointment_controls, flow_example_pins.calendar_matrix)
DATES = (flow_date_demos.date_sources, flow_date_demos.date_exits, flow_date_demos.date_controls,
         flow_date_demos.return_jobs, flow_date_demos.return_controls)
ALL = (SHORT + LARGE + TIMESTAMPS + BOOKING + CATALAN + FRONTS + ALIGNMENTS
       + VETO + RELATIONS + TURNS + CONTEXTS + OPTIONS + SKEW + STATISTICS + ALLOCATION + HALL
       + TIMED + TEAM + ADDRESS + OVERLAP + TALLY + STAGES + CADENCE + ARBITRATION + ADMISSIONS
       + REVIVAL + HANDOFF + SWITCH + PRIORITY + DUPLEX + DEADLINES + STANDING + PANEL + OPPORTUNITY + FLOW
       + INTERACTIONS + DATES + (quiet_trials.quiet_repair, dial_trials.identify_rules))
SUITES = {f.__name__: f for f in ALL}
require(len(SUITES) == len(ALL), "Repeated network suite")


def summary(reports):
    """Content identity independent of partitioning and local paths."""
    records = {}
    edges = 0
    for case in reports:
        k = case["name"]
        require(k not in records and case["edges"] > 0, "Repeated or empty experiment")
        records[k] = case["reference_sha256"]
        edges += case["edges"]
    require(records, "Empty network suite")
    content = "".join(f"{name} {records[name]}\n" for name in sorted(records))
    return dict(sessions=len(records), chip_edges=edges, trace_sha256=sha256(content.encode()).hexdigest())
