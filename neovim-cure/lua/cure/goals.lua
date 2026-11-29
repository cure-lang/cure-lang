--- Live proof-state goal view for Cure buffers, backed by LSP `cure/proofState`.
local M = {}

local state = {
  bufnr = nil,
  winid = nil,
  source_bufnr = nil,
  augroup = nil,
  request_seq = 0,
  cancel_fn = nil,
}

local function find_cure_client(bufnr)
  local clients = vim.lsp.get_clients({ bufnr = bufnr, name = "cure-lsp" })
  if #clients > 0 then
    return clients[1]
  end
  clients = vim.lsp.get_clients({ bufnr = bufnr })
  return clients[1]
end

local function ensure_panel_buf()
  if state.bufnr and vim.api.nvim_buf_is_valid(state.bufnr) then
    return state.bufnr
  end

  local buf = vim.api.nvim_create_buf(false, true)
  vim.bo[buf].buftype = "nofile"
  vim.bo[buf].bufhidden = "hide"
  vim.bo[buf].swapfile = false
  vim.bo[buf].modifiable = false
  vim.bo[buf].filetype = "cure-goals"
  vim.api.nvim_buf_set_name(buf, "Cure Goals")
  state.bufnr = buf
  return buf
end

local function set_lines(lines)
  local buf = ensure_panel_buf()
  vim.bo[buf].modifiable = true
  vim.api.nvim_buf_set_lines(buf, 0, -1, false, lines)
  vim.bo[buf].modifiable = false
end

local function render_goals(goals)
  if not goals or #goals == 0 then
    return {
      "Cure Goals",
      "──────────",
      "No proof state at this position (not a proof-completion claim).",
    }
  end

  local lines = {
    string.format("Cure Goals (%d)", #goals),
    "──────────────",
  }

  for idx, goal in ipairs(goals) do
    local header = string.format("Goal %d", idx)
    if goal["function"] and goal["function"] ~= "" then
      header = header .. " — " .. goal["function"]
    end
    table.insert(lines, "")
    table.insert(lines, header)

    local ctx = goal.context or {}
    for _, hyp in ipairs(ctx) do
      table.insert(lines, "  " .. tostring(hyp))
    end
    table.insert(lines, "  ⊢ " .. tostring(goal.goal or ""))
  end

  return lines
end

--- True when the goals split window is currently open.
---@return boolean
function M.is_open()
  return state.winid ~= nil and vim.api.nvim_win_is_valid(state.winid)
end

local function clear_autocmds()
  if state.augroup then
    pcall(vim.api.nvim_del_augroup_by_id, state.augroup)
    state.augroup = nil
  end
end

local function attach_autocmds()
  clear_autocmds()
  state.augroup = vim.api.nvim_create_augroup("cure_goals_view", { clear = true })

  vim.api.nvim_create_autocmd({ "CursorHold", "CursorHoldI", "BufEnter", "BufWritePost" }, {
    group = state.augroup,
    pattern = "*.cure",
    callback = function(args)
      if M.is_open() then
        state.source_bufnr = args.buf
        M.refresh(args.buf)
      end
    end,
  })
end

--- Request `cure/proofState` for `source_bufnr` at the cursor and update the panel.
---@param source_bufnr integer|nil
function M.refresh(source_bufnr)
  if not M.is_open() then
    return
  end

  local bufnr = source_bufnr or state.source_bufnr or vim.api.nvim_get_current_buf()
  if not vim.api.nvim_buf_is_valid(bufnr) then
    return
  end

  if bufnr == state.bufnr then
    bufnr = state.source_bufnr
    if not bufnr or not vim.api.nvim_buf_is_valid(bufnr) then
      return
    end
  end

  local client = find_cure_client(bufnr)
  if not client then
    set_lines({
      "Cure Goals",
      "──────────",
      "Cure language server is unavailable.",
    })
    return
  end

  if state.cancel_fn then
    pcall(state.cancel_fn)
    state.cancel_fn = nil
  end

  local win = vim.fn.bufwinid(bufnr)
  local pos_params = vim.lsp.util.make_position_params(win ~= -1 and win or 0, client.offset_encoding or "utf-16")
  local version = vim.lsp.util.buf_versions and vim.lsp.util.buf_versions[bufnr] or nil
  local params = {
    textDocument = {
      uri = pos_params.textDocument.uri,
      version = version,
    },
    position = pos_params.position,
    version = version,
  }

  state.request_seq = state.request_seq + 1
  local seq = state.request_seq

  local ok, req_id = client:request("cure/proofState", params, function(err, result)
    if seq ~= state.request_seq or not M.is_open() then
      return
    end
    state.cancel_fn = nil

    if err then
      if err.code == -32801 then
        -- Document modified/stale; wait for the next cursor/save refresh.
        return
      end
      set_lines({
        "Cure Goals",
        "──────────",
        "Unable to load proof state: " .. tostring(err.message or err.code or "unknown error"),
      })
      return
    end

    local goals = type(result) == "table" and result.goals or {}
    set_lines(render_goals(goals))
  end, bufnr)

  if ok and req_id then
    state.cancel_fn = function()
      client:cancel_request(req_id)
    end
  end
end

--- Open the Cure Goals split window and refresh from the current buffer.
function M.open()
  local cur_buf = vim.api.nvim_get_current_buf()
  if cur_buf ~= state.bufnr then
    state.source_bufnr = cur_buf
  end

  if M.is_open() then
    M.refresh(state.source_bufnr)
    return
  end

  local origin_win = vim.api.nvim_get_current_win()
  local buf = ensure_panel_buf()

  vim.cmd("botright vsplit")
  local win = vim.api.nvim_get_current_win()
  vim.api.nvim_win_set_buf(win, buf)
  vim.api.nvim_win_set_width(win, 48)
  vim.wo[win].number = false
  vim.wo[win].relativenumber = false
  vim.wo[win].signcolumn = "no"
  vim.wo[win].wrap = true
  vim.wo[win].cursorline = false
  state.winid = win

  set_lines({
    "Cure Goals",
    "──────────",
    "Loading proof state…",
  })

  if vim.api.nvim_win_is_valid(origin_win) then
    vim.api.nvim_set_current_win(origin_win)
  end

  attach_autocmds()
  M.refresh(state.source_bufnr)
end

--- Close the Cure Goals split window.
function M.close()
  if state.cancel_fn then
    pcall(state.cancel_fn)
    state.cancel_fn = nil
  end
  clear_autocmds()
  if M.is_open() then
    pcall(vim.api.nvim_win_close, state.winid, true)
  end
  state.winid = nil
end

--- Toggle the Cure Goals split window.
function M.toggle()
  if M.is_open() then
    M.close()
  else
    M.open()
  end
end

return M
