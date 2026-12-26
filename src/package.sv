`default_nettype none
module pinwheel_streaming_ready_quad_d2(
  input wire clk,
  input wire initialize,
  input wire csn,
  input wire sck,
  input wire [3:0] mosi,
  input wire [1:0] raw_inputs,
  output wire [3:0] miso,
  output wire ready,
  output wire busy,
  output wire [2:0] levels,
  output wire [2:0] enabled
);
  wire core_initialize;
  wire [3:0] core_command;
  wire [5:0] core_address;
  wire [63:0] core_word;
  wire [6:0] core_count;
  wire [2:0] core_idle_levels;
  wire [2:0] core_idle_enabled;
  wire [15:0] core_start_count;
  wire [15:0] core_expected_generation;
  wire [15:0] core_expected_transfer;
  wire core_tx_push;
  wire [31:0] core_tx_data;
  wire [5:0] core_tx_bits;
  wire core_rx_pop;
  wire [1:0] core_raw_inputs;
  wire status_valid;
  wire status_busy;
  wire status_retained;
  wire status_pending;
  wire status_rejected;
  wire status_stalled;
  wire status_fault;
  wire status_waiting_tx;
  wire status_waiting_rx;
  wire [15:0] status_generation;
  wire [15:0] status_transfer;
  wire [2:0] status_phase;
  wire [6:0] status_pc;
  wire [15:0] status_remaining;
  wire [15:0] status_total;
  wire [2:0] status_levels;
  wire [2:0] status_enabled;
  wire [3:0] status_tx_free;
  wire [3:0] status_tx_queued;
  wire [3:0] status_rx_queued;
  wire [31:0] status_rx_data;
  wire [5:0] status_rx_bits;
  wire [15:0] status_tx_accepted;
  wire [15:0] status_tx_consumed;
  wire [15:0] status_rx_produced;
  wire [15:0] status_rx_popped;
  wire [1:0] status_stage1;
  wire [1:0] status_stage2;
  pinwheel_streaming_quad_frontend frontend(
    .clk(clk),
    .initialize(initialize),
    .csn(csn),
    .sck(sck),
    .mosi(mosi),
    .raw_inputs(raw_inputs),
    .status_valid(status_valid),
    .status_busy(status_busy),
    .status_retained(status_retained),
    .status_pending(status_pending),
    .status_rejected(status_rejected),
    .status_stalled(status_stalled),
    .status_fault(status_fault),
    .status_waiting_tx(status_waiting_tx),
    .status_waiting_rx(status_waiting_rx),
    .status_generation(status_generation),
    .status_transfer(status_transfer),
    .status_phase(status_phase),
    .status_pc(status_pc),
    .status_remaining(status_remaining),
    .status_total(status_total),
    .status_levels(status_levels),
    .status_enabled(status_enabled),
    .status_tx_free(status_tx_free),
    .status_tx_queued(status_tx_queued),
    .status_rx_queued(status_rx_queued),
    .status_rx_data(status_rx_data),
    .status_rx_bits(status_rx_bits),
    .status_tx_accepted(status_tx_accepted),
    .status_tx_consumed(status_tx_consumed),
    .status_rx_produced(status_rx_produced),
    .status_rx_popped(status_rx_popped),
    .status_stage1(status_stage1),
    .status_stage2(status_stage2),
    .core_initialize(core_initialize),
    .core_command(core_command),
    .core_address(core_address),
    .core_word(core_word),
    .core_count(core_count),
    .core_idle_levels(core_idle_levels),
    .core_idle_enabled(core_idle_enabled),
    .core_start_count(core_start_count),
    .core_expected_generation(core_expected_generation),
    .core_expected_transfer(core_expected_transfer),
    .core_tx_push(core_tx_push),
    .core_tx_data(core_tx_data),
    .core_tx_bits(core_tx_bits),
    .core_rx_pop(core_rx_pop),
    .core_raw_inputs(core_raw_inputs),
    .miso(miso),
    .ready(ready)
  );
  pinwheel_streaming_ready_core_d2 core(
    .clk(clk),
    .initialize(core_initialize),
    .command(core_command),
    .address(core_address),
    .word(core_word),
    .count(core_count),
    .idle_levels(core_idle_levels),
    .idle_enabled(core_idle_enabled),
    .start_count(core_start_count),
    .expected_generation(core_expected_generation),
    .expected_transfer(core_expected_transfer),
    .tx_push(core_tx_push),
    .tx_data(core_tx_data),
    .tx_bits(core_tx_bits),
    .rx_pop(core_rx_pop),
    .raw_inputs(core_raw_inputs),
    .valid(status_valid),
    .busy(status_busy),
    .retained(status_retained),
    .pending(status_pending),
    .rejected(status_rejected),
    .stalled(status_stalled),
    .fault(status_fault),
    .waiting_tx(status_waiting_tx),
    .waiting_rx(status_waiting_rx),
    .generation(status_generation),
    .transfer(status_transfer),
    .phase(status_phase),
    .pc(status_pc),
    .remaining(status_remaining),
    .total(status_total),
    .levels(status_levels),
    .enabled(status_enabled),
    .tx_free(status_tx_free),
    .tx_queued(status_tx_queued),
    .rx_queued(status_rx_queued),
    .rx_data(status_rx_data),
    .rx_bits(status_rx_bits),
    .tx_accepted(status_tx_accepted),
    .tx_consumed(status_tx_consumed),
    .rx_produced(status_rx_produced),
    .rx_popped(status_rx_popped),
    .stage1(status_stage1),
    .stage2(status_stage2)
  );
  assign busy = status_busy;
  assign levels = status_levels;
  assign enabled = status_enabled;
endmodule
`default_nettype wire
